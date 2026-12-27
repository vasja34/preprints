"use strict";
(() => {
  // Keep a complete static run if a dependency is missing during startup.
  const main = document.querySelector("main");
  const saved = main.cloneNode(true);
  try {
    const {q, names, objects, firstDeck, windowRank, reports, sweep, loops, cutCounts} = crossings;
    const el = id => document.getElementById(id);
    const many = query => [...document.querySelectorAll(query)];
    const put = (id,value) => { el(id).textContent = value; };
    const pressed = (node,flag) => node.setAttribute("aria-pressed",String(flag));
    const attr = (id,dict) => {
      for (const [key,value] of Object.entries(dict)) el(id).setAttribute(key,String(value));
    };
    const textList = a => a.map(x=>q(x)).join(", ");
    function table(id, rows, headings=true, selected=0) {
      el(id).replaceChildren(...rows.map((row,i)=>{
        const tr = document.createElement("tr");
        for (const [j,entry] of row.entries()) {
          const cell = document.createElement(j===0 && headings ? "th" : "td");
          if (cell.tagName==="TH") cell.scope="row";
          if (selected && ((headings && j===selected)||(!headings && i===selected-1))) {
            cell.className="selected";
          }
          cell.textContent=typeof entry==="number"?q(entry):entry;
          tr.append(cell);
        }
        return tr;
      }));
    }
    const groups = {
      move:{flat:false,done:true}, probe:{factor:3,prime:3,digits:2,swap:false},
      deck:{cards:firstDeck,slots:2,scope:"full",reveal:false},
      mystery:{secret:null,shown:false}, graph:{minus:1,chord:true,keep:5},
      chain:{other:9,broken:false}, loop:{budget:5}, six:{subset:11,order:3}
    };
    const initial = Object.assign({}, ...Object.values(groups));
    let state = {...initial};

    function moves({flat,done}) {
      const hint = flat ? "The graph itself reaches (2, 0). Missing fraction = 0."
        : done ? "Add (2, 1) and (0, −1). Only the sum reaches (2, 0). Missing fraction = 1/2."
        : "The first move stops at (2, 1), one square high. Which vertical correction will work?";
      put("answer",hint);
      put("pic-desc",hint);
      attr("guide",{d:flat?"M18 141H356":"M18 165L309 19.5"});
      attr("first",{d:flat?"M66 141H222l-12 -7m12 7l-12 7":"M66 141L226 61l-15 0m15 0l-9 12"});
      attr("next",{visibility:!flat && done?"visible":"hidden"});
      attr("first-tip",{visibility:flat?"hidden":"visible"});
      put("flat",flat?"Restore slope":"Flatten");
      pressed(el("single"),!done);
      pressed(el("together"),done);
      pressed(el("flat"),flat);
    }
    function depth(s,probe) {
      const {m,out,length,r}=probe;
      const label = out.length<=7?out.join(", "):out.slice(0,6).join(", ")+", … ("+out.length+" total)";
      put("modulus","×"+s.factor+" modulo "+m+" · outputs "+label);
      el("places").replaceChildren(...Array.from({length:s.digits},(_,i)=>{
        const tile=document.createElement("span");
        tile.textContent=i<length?"free":"0";
        if (i>=length) tile.className="off";
        return tile;
      }));
      put("rank","Free places = "+length+" of "+s.digits+". Active fraction r = "+q(r)+".");
      const x=(1-r)/4, y=.5-x;
      table("signs",[["Y = +1",x,y],["Y = −1",y,x]]);
      put("contrast","Variance of Y + D = "+q(8*x)+". Variance of Y − D = "+q(8*y)+
        ". Difference divided by 4 = "+q(2*(y-x))+".");
      put("swap",s.swap?"Use the remainder":"Try counting the same parts twice");
      put("mistake",s.swap ? "Repeating the separate count gives "+q(x)+" + "+q(x)+" = "+q(2*x)+
          (r===0?". Here the rule happens to work. Raise the depth or change the map.":
          ". The upper row falls short of 1/2 by "+q(r/2)+". Keep the table above.") :
          "The second column is the remainder of each row.");
    }
    function deck(s,r) {
      const {scores,terms,a,b,alpha,price}=reports(s.cards,s.slots,r);
      put("summary-deck","Descending scores "+textList(scores)+". Balance "+q(alpha)+". Map rank "+q(r)+".");
      const path="M37 157L"+(37+70*s.slots)+" "+(157-128*r)+"L317 157";
      attr("tent-line",{d:path});
      attr("tent-fill",{d:path+"Z"});
      attr("tent",{"aria-label":r===0?"No shortfall at any mass.":
        "Shortfall peaks at "+q(r/4)+" for upper mass "+q(alpha)+"."});
      many("#marks circle").forEach((dot,i)=>{
        dot.setAttribute("cy",157-512*terms[i][3]);
        dot.setAttribute("fill",terms[i][4]?"#943d2b":"#fffefb");
        dot.setAttribute("stroke","#943d2b");
      });
      put("anchor","At balance "+q(alpha)+" the requirement takes "+s.slots+" of four positions. "+
        "The graph side supplies "+q(a)+". The vertical side supplies "+q(b)+".");
      table("reports",terms,false,s.slots);
      put("total","Cost C = "+terms.map(row=>q(row[5])).join(" + ")+" = "+q(price)+".");
      el("shift").disabled = Math.max(...s.cards)>19;
      el("unshift").disabled = Math.min(...s.cards)<-7;
    }
    function inverse(s,r) {
      const deal=s.secret!==null;
      const rank=deal?1:r;
      const covered=deal&&!s.shown;
      const {prices,profile,shape}=sweep(s.secret||s.cards,rank);
      put("sweep-caption",deal?"Hidden deck · known rank 1":"Map of rank "+q(rank)+" from section 03");
      put("deal",covered?"Four equally likely integers. Recover them relative to their mean.":deal ?
          "Actual deal "+textList(s.secret)+". The prices alone are unchanged by any common shift.":"");
      el("uncover").hidden=!covered;
      el("release").hidden=!deal;
      el("shift").hidden=el("unshift").hidden=deal;
      table("sweep", [["Price",...prices],["Profile",...(covered?["?","?","?"]:profile||["—","—","—"])]],
              true,deal?0:s.slots);
      put("back",covered?"Try your answer before uncovering the cards.":shape?
        "Centered scores "+textList(shape)+".":"Rank zero. Every deck gives zero prices. No inverse.");
    }
    function predict(s,r) {
      const x=reports(s.cards,s.slots,1).price, y=reports(firstDeck,s.slots,1).price;
      const z=reports(s.cards,s.slots,r).price, expected=reports(firstDeck,s.slots,r).price;
      put("pair-caption","Prices at balance "+q(s.slots/4));
      table("rectangle",[["Full",x,y],["§02",z,s.reveal?expected:"?"]]);
      put("reveal",s.reveal?"Hide lower right":"Reveal lower right");
      const direct=s.reveal?" Direct price = "+q(expected)+".":"";
      put("forecast",x===0?"Zero calibration. Every map fits the left column."+direct:
        s.reveal?"Prediction ("+q(z)+" ÷ "+q(x)+") × "+q(y)+" = "+q(z/x*y)+"."+direct:
        "Use these three prices to predict the fourth.");
    }
    function network(s) {
      const {cycles,numerator,scale,length,leading}=loops(s.minus,s.chord,s.keep);
      const signed=names.map((name,i)=>name+(s.minus&(1<<i)?" −":" +"));
      many("[data-edge]").forEach((node,i)=>{
        const enabled=i<4||s.chord;
        node.disabled=!enabled;
        node.textContent=enabled?signed[i]:"AC off";
        pressed(node,enabled && !!(s.minus&(1<<i)));
        const line=el("edge"+i);
        line.classList.toggle("negative",!!(s.minus&(1<<i)));
        line.setAttribute("visibility",enabled?"visible":"hidden");
        put("edge-label"+i,enabled?signed[i].slice(-1):"");
      });
      attr("network",{"aria-label":"Edge signs "+signed.slice(0,s.chord?5:4).join(", ")});
      put("loops",cycles.length ? "Negative loops "+cycles.join(", ")+". The first term at small p is "+
        (leading>1?leading:"")+(length===3?"p³.":"p⁴.") : "No negative loop. The signal vanishes at all probabilities.");
      put("signal","At p = "+q(s.keep/10,10)+", the expected rank gap is "+q(numerator/scale,scale)+".");
      put("network-price",q(numerator/(5*scale),5*scale));
      const xs=s.cards.slice().sort((a,b)=>b-a);
      const K8=xs[0]+xs[1]-xs[2]-xs[3];
      const G=q(numerator/scale,scale);
      const C=q(numerator*K8/(20*scale),20*scale);
      put("summary-link","Visible scores "+textList(s.cards)+". Retention "+q(s.keep/10,10)+
        ". Negative loops "+(cycles.join(", ")||"none")+".");
      put("common","G = "+G+", K = "+q(K8/8)+". The expected price difference is 2KG/5 = "+C+".");
      put("diagnosis",K8===0?"A constant law erases the contrast. The prices alone say nothing about negative loops.":
        numerator>0?"A positive K gives the rank gap back as 5 × "+C+" ÷ (2 × "+q(K8/8)+") = "+G+
        ". Making the scores equal erases the signal while leaving the loops in place.":
        s.keep===0?"No edge survives. This setting cannot detect a negative loop.":
        "The positive calibration and retention show that the network has no negative loop.");
      const recovered=(s.chord?[["DA","ABCD"],["AC","ABC"]]:[["DA","ABCD"]]).map(([name,cycle])=>{
        const binary=3*K8/20, rational=binary+(cycles.includes(cycle)?K8/20:0);
        return [name,q(rational,20),q(binary,20),cycle,K8===0?"unknown":rational>binary?"−":"+"];
      });
      table("read-signs",recovered,false);
      put("tree-signs","Current signs "+signed.slice(0,s.chord?5:4).join(", ")+". "+
        (K8===0?"A constant deck cannot read the signs.":"With a positive path the remaining signs are "+
        recovered.map(row=>row[0]+" "+row[4]).join(", ")+"."));
      put("overlap",cycles.length>1?"The two loop events overlap when all five edges survive. Count that case once.":
        cycles.length===1?"All four sides must survive. The exact response is p⁴.":"Try changing every sign incident to A. The products around all loops stay the same.");
    }
    function homology(s,probe) {
      const a=s.factor,b=s.other,h=s.digits;
      const x=windowRank(b,s.prime,h).length, y=probe.length;
      put("composite","t → "+(s.broken?"("+b+"t, 0)":"(0, "+b+"t)")+
        "     (x, y) → "+a+"x     Composite = "+(s.broken?a*b+"t":"0"));
      put("from-map","Section 02 supplies a = "+a+", prime "+s.prime+" and depth "+h+".");
      table("chains",[["In",x,h-x,1-x/h],["Out",y,h-y,1-y/h]]);
      put("homology",s.broken?"No integer complex. The composite is nonzero. No homology prediction.":
        "Length "+2*h+" − "+y+" − "+x+" = "+(2*h-y-x)+". The two variance changes predict "+
        h+" × ("+q(1-x/h)+" + "+q(1-y/h)+") = "+(2*h-x-y)+".");
    }
    function faces(s) {
      const b=s.budget, edges=b>=4;
      for (const [id,report,fill,span] of [["dyad","row-d",b>=6,"1/6"],["triad","row-t",b>=4,"0"]]) {
        const figure=el(id), face=figure.querySelector("path");
        face.setAttribute("stroke",edges?"#126657":"none");
        face.setAttribute("fill",fill?"#b2ded1":"none");
        const result=fill?"Filled.":edges?"Outline only.":"Three separate points.";
        figure.setAttribute("aria-label",result);
        put(report,result+" The hole lasts "+span+".");
      }
      put("comparison","At "+q(b/12)+(b<4?" neither row has edges.":b<6?
        " only the first triangle has a hole.":" both faces are filled."));
    }
    function allPairs(s) {
      const {within,across,selected,i,j}=cutCounts(s.subset);
      many("[data-point]").forEach((node,t)=>pressed(node,selected.includes(objects[t])));
      put("picks",selected.length?"Selected "+selected.join(", ")+".":"No object selected.");
      put("within",within);
      put("across",across);
      put("cut","Across − within = "+across+" − "+within+" = ("+i+" − "+j+")² = "+(across-within)+".");
      put("stretch","At k = "+s.order+" the factor for all matrices is "+
        q(s.order/(2*(1-2**-s.order)),2**s.order-1)+". The six still require 4/3.");
    }
    const fields=["factor","prime","digits","slots","scope","chord","keep","other","broken","budget","order"];
    const inputs=many(".inputs input");
    function validation(ok) {
      put("card-error",ok?"Use whole numbers from −12 to 24.":
        "Choose whole numbers from −12 to 24. Results still use the last valid deck.");
      el("card-error").classList.toggle("invalid",!ok);
      inputs.forEach(field=>attr(field.id,{"aria-invalid":field.value===""||!field.validity.valid}));
    }
    function render(s,cards=true) {
      for(const id of fields) {
        const input=el(id);
        if(input.type==="checkbox") input.checked=s[id];
        else input.value=String(s[id]);
      }
      if(cards) inputs.forEach((node,i)=>{node.value=String(s.cards[i]);});
      validation(true);
      put("factor-value",s.factor);
      put("digits-value",s.digits);
      put("keep-value",q(s.keep/10,10));
      put("budget-value",q(s.budget/12));
      put("order-value",s.order);
      const probe=windowRank(s.factor,s.prime,s.digits);
      const r=s.scope==="full"?1:probe.r;
      moves(s);
      depth(s,probe);
      deck(s,r);
      inverse(s,r);
      predict(s,probe.r);
      network(s);
      homology(s,probe);
      faces(s);
      allPairs(s);
    }
    function remember(method) {
      // Support ordinary file URLs. The controls do not depend on writable history.
      try {
        window.history[method]({fieldView:state},"");
      } catch { /* Some document viewers disallow modifying history. */ }
    }
    function update(next,save=true,cards=true) {
      if (["factor","digits","prime","cards","slots"].some(k=>k in next)) {
        next={reveal:false,...next};
      }
      const target={...state,...next};
      render(target,cards);
      state=target;
      if (save && JSON.stringify(history.state?.fieldView)!==JSON.stringify(state)) remember("pushState");
    }
    function act(id,change) {
      el(id).addEventListener("click",()=>update(typeof change==="function"?change():change));
    }
    render(state);
    act("single",{done:false});
    act("together",{done:true});
    act("flat",()=>({flat:!state.flat,done:true}));
    act("swap",()=>({swap:!state.swap}));
    act("shallow",{...groups.probe,digits:1});
    act("triple",groups.probe);
    act("nine",{...groups.probe,factor:9});
    act("original",{cards:firstDeck});
    act("restore-graph",groups.graph);
    act("switch-a",()=>({minus:state.minus^(state.chord?25:9)}));
    act("paper-chain",{...groups.probe,factor:9,other:3,broken:false});
    act("restore-law",{cards:firstDeck});
    act("erase-law",{cards:[3,3,3,3]});
    act("changed",{cards:[-3,-1,1,3]});
    act("ties",{cards:[-3,1,1,5]});
    act("constant",{cards:[3,3,3,3]});
    act("shift",()=>({cards:state.cards.map(x=>x+5)}));
    act("unshift",()=>({cards:state.cards.map(x=>x-5)}));
    act("blind",()=>({secret:Array.from({length:4},()=>Math.floor(13*Math.random())-6),shown:false}));
    act("uncover",{shown:true});
    act("release",groups.mystery);
    act("reveal",()=>({reveal:!state.reveal}));
    act("early",{budget:3});
    act("birth",{budget:4});
    act("full",{budget:6});
    act("balanced",{subset:9});
    const reset=document.querySelector(".rail .reset");
    reset.addEventListener("click",()=>update(initial));
    for (const node of many("[data-reset]")) {
      node.addEventListener("click",()=>update(groups[node.dataset.reset]));
    }
    for (const node of many("[data-edge]")) {
      node.addEventListener("click",()=>update({minus:state.minus^(1<<Number(node.dataset.edge))}));
    }
    for (const node of many("[data-point]")) {
      node.addEventListener("click",()=>update({subset:state.subset^(1<<Number(node.dataset.point))}));
    }
    for (const id of fields) {
      const input=el(id);
      const change=save=>{
        const value=input.type==="checkbox"?input.checked:id==="scope"?input.value:Number(input.value);
        update({[id]:value},save);
      };
      if (input.type==="range") input.addEventListener("input",()=>change(false));
      input.addEventListener("change",()=>change(true));
    }
    for(const input of inputs) {
      const change=save=>{
        if (!inputs.every(node=>node.value!==""&&node.validity.valid)) return validation(false);
        update({cards:inputs.map(node=>Number(node.value))},save,false);
      };
      input.addEventListener("input",()=>change(false));
      input.addEventListener("change",()=>change(true));
    }
    addEventListener("popstate",event=>{
      const old=event.state?.fieldView;
      if (old) {
        state=old;
        render(state);
      } else remember("replaceState");
    });
    // Anchor jumps create their own history entries.
    addEventListener("hashchange",()=>{ if (!history.state?.fieldView) remember("replaceState"); });
    addEventListener("pageshow",()=>render(state));
    remember("replaceState");
    document.documentElement.classList.add("ready");
  } catch (error) {
    document.documentElement.classList.remove("ready");
    main.replaceWith(saved);
    console.warn("The worked run remains available.",error);
  }
})();
