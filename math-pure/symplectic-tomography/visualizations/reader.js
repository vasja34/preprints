"use strict";
(() => {
  const $ = id => document.getElementById(id);
  const all = query => Array.from(document.querySelectorAll(query));
  const say = (id, words) => {
    const node = $(id);
    if (node.textContent !== String(words)) node.textContent = words;
  };
  const update = (id, words, warning = false) => {
    say(id, words);
    $(id).classList.toggle("bad", warning);
  };
  const number = n => String(n).replace("-", "−");
  const fraction = (x, y) => !x || y === 1 ? number(x) : `${number(x)}/${y}`;
  const clamp = (x, a, b) => Math.min(b, Math.max(a, x));
  const point = (x, y) => `${+x.toFixed(3)} ${+y.toFixed(3)}`;
  const rad = degrees => Math.PI * degrees / 180;
  const cos = a => Math.cos(rad(a)), sin = a => Math.sin(rad(a));
  const fmt = x => +x.toFixed(3);
  const path = (d, name) => `<path class="${name}" d="${d}"/>`;
  const line = (x, y, X, Y, name) => path(`M${point(x,y)}L${point(X,Y)}`, name);
  const dot = (x, y, r, name) => `<circle class="${name}" cx="${fmt(x)}" cy="${fmt(y)}" r="${r}"/>`;
  const box = (x, y, width, height, name) =>
    `<rect class="${name}" x="${fmt(x)}" y="${fmt(y)}" width="${fmt(width)}" height="${fmt(height)}"/>`;
  const label = (x, y, text, name = "") =>
    `<text x="${fmt(x)}" y="${fmt(y)}" class="${name}">${text}</text>`;
  const arrow = (x,y,X,Y,color,tip=13) => {
    const a = Math.atan2(Y-y,X-x);
    const dx = Math.cos(a)*tip, dy = Math.sin(a)*tip;
    return line(x,y,X-dx*.86,Y-dy*.86,"line " + color) +
      path(`M${point(X,Y)}L${point(X-dx+dy*.46,Y-dy-dx*.46)} ${point(X-dx-dy*.46,Y-dy+dx*.46)}Z`, "paint-"+color);
  };
  const draw = (id, shapes, alt) => {
    const graph = $(id);
    graph.innerHTML = shapes;
    graph.setAttribute("aria-label", alt);
  };
  const tableOf = (title, rows, labels=["x₁","x₂","y₁","y₂"]) => {
    const head = labels.map(x=>`<th scope="col">${x}</th>`).join("");
    const body = rows.map((row,i)=>`<tr><th scope="row">${labels[i]}</th>` +
      row.map((v,j)=>`<td class="${v===null?"unknown":i===j?"diagonal":""}">${v===null?"?":number(v)}</td>`).join("")+
      "</tr>").join("");
    return `<table class="gram-table"><caption>${title}</caption><thead><tr><th scope="col">·</th>${head}</tr></thead><tbody>${body}</tbody></table>`;
  };
  const signedEnergy = (G,v) => G.reduce((total,row,i)=>
    total+v[i]*row.reduce((partial,x,j)=>partial+x*v[j],0),0);
  const share = c => (Math.PI-Math.acos(c))/(2*Math.PI);
  const hiddenTip = () => {
    const m = [3,1,2][s.seal], degrees=180-45*m;
    // The observation and the marked area determine b = cot(angle).
    const b = Math.round(cos(degrees)/sin(degrees));
    const G = [[1,b],[b,1+b*b]], expected = signedEnergy(G,[1,1]);
    const ok = s.sumGuess===expected, arc = m===2 ? "1/4" : m+"/8";
    say("sealed-rank",`The joint zero cut gives ${arc} of a turn.`);
    const hint = `The angle is 180° − ${45*m}° = ${degrees}°. At height one the horizontal step is ${number(b)}.`;
    const check = `${hint} Adding blue gives (${1+b}, 1). Square and add to get ${expected}. This prediction cost no third reply.`;
    update("seal-reply",ok?check:!s.sumGuess?"Choose the squared length of the sum.":hint+" Now add one horizontal step and try again.", !!s.sumGuess && !ok);
    $("seal-table").hidden = !ok;
    $("seal-table").innerHTML = ok ? tableOf("Two answers give this entire table",G,["Blue","Plum"]) : "";
  };
  const start = Object.freeze({
    guess:0, side:1, slot:1, trial:0, card:0, phase:0, pick:-1, size:2, p:1, t:1, mag:2, walk:1, pair:0, step:0,
    m:3, n:3, tilt:1, space:0, camera:32, stretch:2, fixed:4, near:10,
    prime:2,level:1,rstage:0,forecast:0,third:0,seal:0,sumGuess:0,desk:0,route:0,turn:0,probe:-1,seed:1,spin:0,receipt:null
  });
  const presets = {
    rankLeft:{side:-1}, rankRight:{side:1},
    plum:{p:0,t:1}, sum:{p:1,t:1}, flat:{p:1,t:0},
    inside:{m:3,n:3}, rim:{m:3,n:4}, outside:{m:4,n:4},
    agree:{m:4,n:4}, opposed:{m:3,n:-3}, edge:{m:3,n:4}
  };
  let s = {...start};
  const dial = () => {
    const {guess, side} = s;
    const angle = side > 0 ? 45 : 135;
    const arcText = side > 0 ? "3/8" : "1/8";
    const polar = (r, a) => point(230+r*cos(a),205-r*sin(a));
    const arc = (r,a,b,k) => path(`M${polar(r,a)}A${r} ${r} 0 0 0 ${polar(r,b)}`,"line "+k);
    let g = dot(230,205,173,"rim") + path("M42 205H418M230 18V205M107 100H353","guide");
    for (let a=0;a<360;a+=5) {
      g += path(`M${polar(a%45 ? 169 : 161,a)}L${polar(173,a)}`,a%45 ? "tick" : "axes");
    }
    const names = "ABCDEFGH";
    const offset = angle/45;
    const sectors = [...names].map((name,i) => {
      const blue = i<4, plum = i>=offset && i<offset+4;
      const marks = [blue,plum].map(v=>v?"yes":"no");
      const reading = `${name} · blue ${marks[0]}, plum ${marks[1]}`;
      const cell = $("slips").querySelectorAll("button")[i];
      cell.setAttribute("aria-label",reading);
      cell.classList.toggle("both",blue && plum);
      cell.querySelectorAll("i").forEach((node,j) => {
        node.textContent = marks[j] === "yes" ? "✓" : "·";
        node.classList.toggle("yes",marks[j]==="yes");
      });
      return {name,reading,both:blue && plum};
    });
    const shared = sectors.filter(v=>v.both).map(v=>v.name).join(", ");
    $("slips").hidden = !guess;
    say("sector-reading", sectors[s.slot].reading + ". Both say yes in " + shared + ".");
    if (!guess) {
      g += path("M125 100V205M335 100V205","guide");
      for (const hand of [-1,1]) {
        const x = 230 + hand*105;
        g += arrow(230,205,x,100,"plum") + label(230+hand*74,81,hand>0 ? "Right" : "Left","paint-plum strong");
      }
      g += label(282,232,"1 step","strong paint-blue") + label(230,289,"Squared lengths 1 and 2");
    } else {
      const x = 230+side*105;
      g += line(x,205,x,100,"guide");
      g += arc(157,-90,90,"blue") + arc(146,angle-90,angle+90,"plum") +
        arc(183,angle-90,90,"teal heavy");
      g += arrow(230,205,x,100,"plum");
      g += arc(42,0,angle,"teal") + label(230+72*cos(angle/2),210-72*sin(angle/2),angle+"°","paint-teal strong");
      g += label(230,274,arcText+" turn","math paint-teal strong") + label(230,297,"shared by both arrows","tiny");
      const mid = -90 + (s.slot+.5)*45;
      const px = 230+198*cos(mid), py = 205-198*sin(mid);
      g += path(`M${polar(113,mid)}L${polar(138,mid)}`,"needle") +
        dot(px,py,12,"sector-pin") + label(px,py+5,names[s.slot],"tiny strong paint-white");
    }
    g += arrow(230,205,335,205,"blue") + dot(230,205,4,"paint-blue");
    const caption = guess ? `The blue and plum semicircles record the two yes regions. Their thick overlap is ${180-angle}°, or ${arcText} of a turn.` :
      "The tips lie on the upper dashed line. The vertical drop to the blue line measures one step.";
    draw("compass",g,guess ? `An opening of ${angle} degrees leaves ${arcText} of a turn in common. ${sectors[s.slot].reading}.` :
      "Both possible plum arrows rise one step. Their tips are one step left or right of the centre.");
    say("plane-tag",guess ? (side > 0 ? "Right tip" : "Left tip") : "Signed area 1");
    $("side-buttons").hidden = !guess;
    $("prediction").hidden = !guess;
    say("prediction", (guess === 2 ? "Yes. " : "") +
      "Both tips fit. The horizontal step is +1 or −1. Squaring loses its sign. Switch sides and watch the shared arc.");
    say("dial-caption", caption);
  };
  const budget = () => {
    const row = tables.budgets[s.size-1], g = row.g;
    for (const key of ["energy","mixed","original","sums"]) say("cost-"+key,row[key]);
    say("count-title", `Exact worst-case budgets for ${g} ${g===1 ? "pair" : "pairs"}`);
    say("count-reading", `With g = ${g}, the number of free entries is d = g(g + 1) = ${row.mixed}. ` +
     (row.fixed_upper === row.fixed_lower ? `Even if all length questions are fixed in advance, ${row.fixed_upper} is optimal.` :
       `With every length question fixed in advance the optimum lies between ${row.fixed_lower} and ${row.fixed_upper}, inclusive. The exact count for that restriction remains open here.`));
  };
  const tie = () => {
    const {p,t} = s;
    const row = tables.ties.find(r => r.p===p && r.t===t);
    const a = row.twice_left/2, b = row.twice_right/2, c = (a+b)/2;
    const height = row.energy;
    // Display the interval [c−1.8,c+1.8]. Horizontal labels are exact.
    const mid = 240, base = 281, scale = t ? 61/(t*t) : 26;
    const y = base - height*scale;
    let g = path("M31 281H452M42 298V26","axes") + label(23,26,"Q","math") +
      label(458,304,"b","math") + label(22,base+6,0);
    if (t) {
      const low = base-61, rise = 61*1.8**2;
      g += path(`M51 ${low-rise}Q240 ${low+rise} 429 ${low-rise}`,"line plum") +
        line(mid,61,mid,base,"guide") + line(42,low,mid,low,"guide") +
        label(23,low+6,t*t) + label(mid,309,number(c),"paint-plum") +
        label(mid,335,"reflection centre","tiny paint-plum");
    } else {
      g += line(51,y,429,y,"line plum") + label(240,90,"Every lean gives the same length");
    }
    if (height) g += label(23,y+5,height,"paint-blue strong");
    g += line(42,y,438,y,t ? "line blue" : "guide blue");
    for (const [x,v] of [[135,a],[345,b]]) {
      g += line(x,y,x,base,"guide") + dot(x,y,7,"mark") + label(x,309,number(v),"paint-plum strong");
    }
    const answer = `For p = ${number(p)}, t = ${number(t)}, both b = ${number(a)} and b = ${number(b)} give Q = ${height}.`;
    draw("parabola",g,answer);
    say("tie-result",answer);
    say("tie-why",t ? `Reflect about b = −p/t = ${number(c)}. Any two points equally far from that centre tie.` :
        "No plum steps. The length ignores b completely, so any two different leans will do.");
    // Both columns refer to this very same pair until the second walk changes.
    const extra = s.third;
    const horizontal = [0,0,1,-1][extra];
    const qa=(horizontal+a)**2+1, qb=(horizontal+b)**2+1;
    const tag = ["Choose a walk","Plum","Blue + plum","Plum − blue"][extra];
    $("pair-ledger").innerHTML=`<table><caption>One pair of tips</caption><thead><tr><th scope="col">Walk</th><th scope="col">b = ${number(a)}</th><th scope="col">b = ${number(b)}</th></tr></thead>
     <tbody><tr><th scope="row">1 · Blue</th><td>1</td><td>1</td></tr>
     <tr><th scope="row">2 · Chosen above</th><td>${height}</td><td>${height}</td></tr>
     <tr><th scope="row">3 · ${tag}</th><td>${extra?qa:"?"}</td><td>${extra?qb:"?"}</td></tr></tbody></table>`;
    const why = qa===qb ? (t ? "The reflection centre stayed the same. Try another walk." : "These tips are equally far from zero. Squaring still loses their signs. Try a different walk.") :
      "The new walk separates the two shown. Only now would one reading tell you which tip it was.";
    const warning = t===0 ? " With t = 0 infinitely many tips survive the first two answers. One more length can still leave others tied." : "";
    update("third-result",(!extra ? "Pick a third walk. Keep the two columns fixed." :
      `Square the horizontal step b + (${number(horizontal)}) and add 1. You get ${qa} and ${qb}. ${why}`)+warning,!!extra && qa===qb);
  };
  const choices = () => tables.four.filter(row => Math.abs(row.u) === s.mag);
  const sheets = () => {
    const {s:a,u:b} = choices()[s.pair];
    const r = s.trial;
    const drawSheet = (i,x,y,v,w) => {
      const unit = 61, Y = 129;
      const X = 166 - unit*(Math.min(0,x,v,x+v)+Math.max(0,x,v,x+v))/2;
      const px = j => X+j*unit, py = j => Y-j*unit;
      const p = (j,k) => point(px(j),py(k));
      const area = x*w-y*v;
      const blueTip = `(${number(x)}, ${y})`, plumTip = `(${number(v)}, ${w})`;
      let g = "";
      for(let j=-4;j<=4;j++) if(px(j)>10 && px(j)<322) g += line(px(j),17,px(j),146,"paper-rule");
      g += line(10,py(1),322,py(1),"paper-rule")+line(10,Y,322,Y,"axes")+line(X,15,X,148,"axes");
      if (area) {
        g += path(`M${p(0,0)}L${p(x,y)} ${p(x+v,y+w)} ${p(v,w)}Z`,area>0?"sea":"tint") +
          path(`M${p(x,y)}L${p(x+v,y+w)} ${p(v,w)}`,"guide");
      }
      g += arrow(X,Y,px(v),py(w),"plum");
      if (x || y) g += arrow(X,Y,px(x),py(y),"blue");
      else g += dot(X,Y,7,"missing");
      g += dot(X,Y,3.7,"paint-blue");
      g += label(166,174,`Sheet ${i}   ·   signed area ${area>0?"+":""}${number(area)}`,
        "strong "+(area>0?"paint-teal":area?"paint-plum":"paint-grey"));
      const words = `Blue y₁ at ${blueTip}   ·   plum y₂ at ${plumTip}`;
      draw("page-"+i,g,`Sheet ${i}. ${words}. Signed area ${number(area)}.`);
      say("sheet-"+i,words);
    };
    drawSheet(1,a,1,1,0);
    drawSheet(2,r,0,b,1);
    update("cancel", r<0 ? "−1 − 1 = −2. Both turns go clockwise. They reinforce each other. Try the opposite step." :
      r===0 ? "−1 + 0 = −1. Blue has shrunk to a point on sheet two. We need a positive area to cancel the first one." :
      "−1 + 1 = 0. These partners fit. The rightward step makes the second turn counterclockwise. You have found an unmeasured entry.",r!==1);
    say("lean-state",`The rising arrows lean by s = ${number(a)} and u = ${number(b)}. These leans carry over to the next two experiments. Only a trial with total zero is legal there.`);
  };
  const four = () => {
    const rows = choices(), r = rows[s.pair], key = s.walk===1 ? "once" : "twice";
    const answers = rows.map(v => v[key]);
    const tied = value => answers.filter(v => v===value).length > 1;
    let g = label(42,90,"Six","strong") + label(42,111,"replies","strong") +
      label(157,25,"s","math paint-plum") + label(292,25,"u","math paint-plum") +
      label(422,25,"Answer","strong");
    const ys = [56,120,192,256];
    const n = s.pair;
    for (const side of [0,1]) {
      const y = side===0 ? 88 : 224;
      g += line(50,156,132,y,(n >> 1) === side ? "line blue" : "path") +
        label(157,y+6,side ? "−1" : "+1","paint-plum strong");
    }
    $("signs").querySelector("tbody").innerHTML = rows.map(({s:x,u:y},i) => {
      const v = answers[i], collision = tied(v);
      const stroke = i === n ? "line blue" : "path";
      g += line(182,i<2?88:224,265,ys[i],stroke) +
        label(292,ys[i]+6,(y>0?"+":"")+number(y),"paint-plum strong") +
        line(319,ys[i],392,ys[i],stroke) + dot(422,ys[i],22,collision?"tint":i===n?"paint-blue":"wash") +
        label(422,ys[i]+6,v,i===n && !collision ? "strong paint-white" : "strong");
      if (collision) g += label(468,ys[i]+6,"tie","tiny paint-plum");
      return `<tr${i===n?' class="selected" aria-current="true"':""}><td>${number(x)}</td><td>${number(y)}</td><td>${v}</td><td${collision?' class="collision"':""}>${collision?"Tie":"Unique"}</td></tr>`;
    }).join("");
    draw("forks",g,`Reading pairs from plus plus to minus minus gives ${answers.join(", ")}. Selected answer ${r[key]}.`);
    say("printed-prefix","The six squared lengths are "+[r.x1,r.x2,r.sum_x,r.y1,r.y2,r.x1_y2].join(", ")+". The final walk is x₁ + x₂ + y₁ + "+(s.walk===2 ? "2y₂." : "y₂."));
    const separation = new Set(answers).size === rows.length;
    const reply = tied(r[key]) ? "Two tables fit this answer. Try taking y₂ twice." :
      separation ? "Only this table fits. This walk separates all four." : "This reply identifies the table, but two other tables tie at 12.";
    update("walk-result",`With s = ${number(r.s)}, u = ${number(r.u)}, the answer is ${r[key]}. ${reply}`,!separation);
    say("walk-equation",`(1 + s + k)² + (2 + ku)² + 1 + k² = ${r[key]}  with k = ${s.walk}`);
  };
  const decode = () => {
    const row = choices()[s.pair], k = s.step, c = row.y2;
    const shadow = (v,w) => number(v) + "/√" + w;
    const a = k<3 ? shadow(row.s,3) : number(row.s);
    const b = k<1 ? shadow(1,c) : "1";
    const d = k<1 ? shadow(row.u,c) : number(row.u);
    const z = k<2 ? "?" : "1";
    const cell = (x,y,v,j) => box(x-62,y-54,124,108,j?"wash":v==="?"?"paint-white":"tint") +
      label(x,y+8,v,"math "+(j?"paint-blue":"paint-plum"));
    let g = cell(160,103,a,k>2)+cell(284,103,b,k>0)+cell(160,211,z,k>1)+cell(284,211,d,k>0)+
      path("M98 49H346V265H98ZM98 157H346M222 49V265","axes") +
      label(160,32,"y₁","math")+label(284,32,"y₂","math")+
      label(58,110,"x₁","math")+label(58,218,"x₂","math");
    if (k===2) g += path("M270 120L184 194","guide") + path("M179 198L185 182 195 193Z","paint-teal");
    draw("matrix",g,`First column ${a}, ${z}. Second column ${b}, ${d}.`);
    say("selected-hidden",`Selected signs ${row.s===1 ? "+" : "−"} ${row.u>0 ? "+" : "−"}`);
    const parts = [
      ["Three signed shadows","The first two arrows already form perpendicular unit axes. We know just one shadow of y₁, but both shadows of y₂. Start with the complete column."],
      ["Restore the right length",`The horizontal shadows use (1 + ${row.u**2})/${c} = ${c-1}/${c}. The remaining square is 1/${c}. To make the upward step one, multiply the unit arrow by √${c}. Its horizontal steps are 1 and ${number(row.u)}.`],
      ["Copy the known step","The partners have signed area zero. The upper right step must equal the lower left step. Copy the full step 1, after restoring its length. The first partner now has two known steps of length one, one horizontal and one upward."],
      ["Close the left column",`The first shadow uses 1/3 of the squared length. The other two steps use 1 + 1 at full scale. Solve (1 − 1/3) × length² = 2 to get length √3. The two partners have dot product s + u = ${number(row.partner_dot)}.`]
    ];
    $("decode-result").innerHTML = `<h3>${parts[k][0]}</h3><p>${parts[k][1]}</p>`;
    $("previous").disabled = k===0;
    $("next").disabled = k===3;
    const factors = [row.s/Math.sqrt(3),1/Math.sqrt(c),row.u/Math.sqrt(c)];
    const paid = factors.map(x=>share(x).toFixed(6));
    say("decoded-bill",`The two cuts at height one each give 1 − Φ(1). The shared fraction of x₁ and x₂ is 1/4. The three remaining shares, for (x₁, y₁), (x₁, y₂), (x₂, y₂), are approximately ${paid.join(", ")}.`);
    say("decoded-conversion",`For x₁ and y₂ the angle is about 180° − 360° × ${paid[1]} ≈ ${(180-360*share(factors[1])).toFixed(2)}°. Its exact cosine is 1/√${c}. Only the displayed decimals are rounded.`);
    $("decoded-full").hidden = k!==3;
    if (k===3) {
      const G = [[1,0,row.s,1],[0,1,1,row.u],[row.s,1,3,row.s+row.u],[1,row.u,row.s+row.u,c]];
      const total=signedEnergy(G,[1,1,1,1]), diag=G.reduce((v,r,i)=>v+r[i],0);
      $("decode-table").innerHTML=tableOf("All the dot products",G);
      say("decode-test",`The diagonal contributes ${diag}. The six products above it total ${number((total-diag)/2)}. The walk gives ${diag} + 2 × (${number((total-diag)/2)}) = ${total}. No seventh answer was used.`);
    }
  };
  const envelopeOrder = [5,6,0,3,4,1,2,7];
  const caseRow = () => tables.four[envelopeOrder[s.card]];
  const choiceButtons = all("[data-choice]");
  const worksheet = () => {
    const {phase:j, pick} = s;
    const row = caseRow(), {s:a,u:b,y2:c} = row;
    const sign = v => v<0 ? "− "+number(-v) : "+ "+v;
    const shadow = (v,d) => number(v) + "/√" + d;
    const x = 3+a, y = 2+2*b;
    const last = tables.four.filter(r=>r.y2===c).map(r=>r.twice).sort((x,y)=>x-y);
    const tasks = [
      {
        title:"What is the square for y₂?",
        task:"Square its two shadows and subtract their sum from 1. That fraction of the full squared length must equal the square of the rise, which is 1. Choose the full squared length.",
        options:["1/"+c, String(c-1), String(c), "√"+c], correct:2,
        miss:[ "That is the fraction left for the rise. How big is the whole if this fraction is worth one?",
          "The two horizontal squares alone leave out the rise. What square does the rise contribute?", "",
          "That is a length. The diagonal of a dot product table records its square."],
        yes:`The shadows use ${c-1}/${c} of the square. The remaining 1/${c} is worth 1. So the full square is ${c}.`
      },
      {
        title:"Which step can travel?",
        task:`Rescale the right column by √${c}. Choose h for the two steps in the upper right. Their mirror images below the diagonal will fill in too.`,
        options:["−1","1/√"+c,"0","1"], correct:3,
        miss:["The two areas must have opposite signs. Their horizontal steps point the same way. Look at the sign of the upper shadow.",
          "That is a unit shadow. Transfer the actual horizontal step after multiplying by the length.",
          "Zero total area can come from two nonzero areas. The upper right shadow rules out a zero step.", ""],
        yes:`Multiplying gives 1 and ${number(b)}. Sheet one contributes −1. The horizontal step on sheet two must be +1 to cancel it.`
      },
      {
        title:"What is the square for y₁?",
        task:"Its measured shadow accounts for a third of its squared length. You know the copied step and the rise. What is the full squared length?",
        options:["2","3","3/2","√3"], correct:1,
        miss:["Two is the sum of the known squares. They are only two thirds of the whole.", "",
          "A single rise would give this answer. The copied sideways step also contributes one.",
          "Squaring that length gives the number on the diagonal."],
        yes:`Two thirds of the square are worth 1 + 1 = 2. The whole is 3. Multiplying the first shadow by √3 gives ${number(a)}.`
      },
      {
        title:"What do the partners share?",
        task:"Multiply their corresponding full steps and add. The upward steps lie on different sheets. What is the dot product of y₁ and y₂?",
        yes:`The two horizontal products give ${number(a)} ${sign(b)} = ${number(a+b)}. Each rising step meets a zero on the other arrow.`
      },
      {
        title:"Open the envelope",
        task:"Walk along x₁, x₂ and y₁ once, y₂ twice. Add the full steps in each direction, then square and add. Which answer was sealed?",
        options:last.map(number), correct:last.indexOf(row.twice),
        miss:last.map(()=>`Add the first horizontal coordinates as 1 ${sign(a)} + 2. The second sum is 1 + 1 ${sign(2*b)}. Remember the two rises, 1 and 2.`),
        yes:`The walk ends at (${x}, ${number(y)}, 1, 2) in our drawing. The squares give ${x*x} + ${y*y} + 1 + 4 = ${row.twice}.`
      }
    ];
    const dotChoices = Math.abs(b)===1 ? [-2,0,1,2] : [-3,-1,1,3];
    tasks[3].options = dotChoices.map(number);
    tasks[3].correct = dotChoices.indexOf(row.partner_dot);
    tasks[3].miss = dotChoices.map(v=>v===0 ? "Zero signed area is a different condition. Add the two horizontal products with their signs." :
      `Read the top two entries of each partner column. Multiply ${number(a)} by 1, then 1 by ${number(b)}. Add the results.`);
    const task = tasks[j], won = pick === task.correct, solved = j===4 && won;
    const known = j + Number(won);
    say("card-name",`Envelope ${s.card+1} of 8`);
    say("phase-name",solved ? "Table complete" : `Step ${j+1} of 5`);
    say("clue-a",shadow(a,3)); say("clue-b",shadow(1,c)); say("clue-c",shadow(b,c));
    const values = [[1,0,a,1],[0,1,1,b],[a,1,3,a+b],[1,b,a+b,c]];
    const reveal = [[0,0,3,2],[0,0,2,2],[3,2,3,4],[2,2,4,1]];
    const table = $("hidden-table").tBodies[0];
    for (let i=0;i<4;i++) for (let k=0;k<4;k++) {
      const el = table.rows[i].cells[k+1], need = reveal[i][k];
      const shared = (i===0 && k===3 || i===1 && k===2 || i===3 && k===0 || i===2 && k===1);
      el.textContent = need<=known ? number(values[i][k]) : (shared?"h":"?");
      el.className = !need ? "" : need===j+1 && !won ? "target" :
        need<=known ? (shared?"carried":"known") : "blank";
    }
    say("problem",task.title);
    say("task",task.task);
    for (const [i,button] of choiceButtons.entries()) {
      button.textContent = task.options[i];
      button.setAttribute("aria-pressed",pick===i);
      button.disabled = won && i!==pick;
    }
    update("diagnosis",won ? task.yes : pick<0 ? (j===4?"The table is complete. Use it to predict the walk.":"Choose a value. Outlined cells show where this step will take you.") : task.miss[pick],pick>=0 && !won);
    $("step-back").disabled = j===0;
    $("step-on").disabled = !won;
    $("step-on").hidden = solved;
    say("step-on",j===3?"Predict the walk":"Continue");
    $("inspect").hidden = !solved;
    $("lesson").hidden = !solved;
    say("lesson",solved?`Using each arrow once gives ${row.once}. ${row.once===12?
      "The opposite pair of signs gives the same 12 on that walk. Repeating the final step separates them.":
      "Try changing the signs with the same lengths and watch the walk change."}`:"");
  };
  const disk = () => {
    const {m,n,space,camera} = s;
    const r = tables.disk.find(row => row.p5===m && row.q5===n).remaining;
    const xy = `(${fraction(m,5)}, ${fraction(n,5)})`;
    $("camera-row").hidden = !space;
    $("disk-plot").classList.toggle("drag", Boolean(space));
    let g;
    if (space) {
      // Orthographic projection after an azimuthal rotation and 29° elevation.
      const project = (x,y,z) => [
        210+147*(x*cos(camera)-y*sin(camera)),
        255-147*((x*sin(camera)+y*cos(camera))*sin(29)+z*cos(29))
      ];
      const curve = (f,k) => path("M"+Array.from({length:97},(_,i) => point(...f(i/96))).join("L"),k);
      const parallel = (a,k) => curve(t => project(cos(a)*cos(360*t),cos(a)*sin(360*t),sin(a)),k);
      g = parallel(0,"wash");
      for (let a=15;a<90;a+=15) g += parallel(a,"mesh");
      for (let a=0;a<360;a+=30) {
        g += curve(t => project(cos(90*t)*cos(a),cos(90*t)*sin(a),sin(90*t)),"mesh");
      }
      g += parallel(0,"line blue");
      const [x,y] = project(m/5,n/5,0);
      g += line(210,255,x,y,"guide blue") + dot(210,255,3.5,"paint-blue");
      if (r>0) {
        const [X,Y] = project(m/5,n/5,Math.sqrt(r)/5);
        g += line(x,y,X,Y,"line teal") + dot(x,y,5,"hollow") + dot(X,Y,8,"mark");
      } else g += dot(x,y,8,"hollow") + path(`M${x-10} ${y-10}l20 20m0 -20l-20 20`,"line red");
      g += label(210,36,r>0 ? `Upward step √${r}/5` : r===0 ? "No upward step" : "Beyond the base","strong");
    } else {
      g = dot(210,191,151,"sea") + dot(210,191,151,"line blue");
      for (let i=-4;i<=4;i++) for (let j=-4;j<=4;j++) {
        const c = i*i+j*j;
        const k = c<25 ? "paint-teal" : c===25 ? "hollow" : "paint-grey";
        g += dot(210+30.2*i,191-30.2*j,c===25 ? 3.6 : 1.8,k);
      }
      const x = 210+30.2*m, y = 191-30.2*n;
      g += path("M28 191H392M210 16V362","axes") +
        label(386,216,"p","math") + label(188,25,"q","math") +
        label(372,180,1,"tiny") + label(223,29,1,"tiny") + label(44,180,"−1","tiny") + label(229,362,"−1","tiny") +
        line(210,y,x,y,"guide plum") + line(x,191,x,y,"guide plum") + line(210,191,x,y,"line plum") +
        dot(x,y,8,r>0?"mark":"hollow");
      if (r<0) g += path(`M${x-10} ${y-10}l20 20m0 -20l-20 20`,"line red");
    }
    const status = r>0 ? `The remaining ${r}/25 permits a squared length of ${fraction(25,r)}.` :
      r===0 ? "Zero remains. No finite partner length can supply a rise of one." :
      `The remainder ${number(r)}/25 is negative. Even a unit vector with these shadows is impossible.`;
    say("disk-caption",space ?
      "The grid shows the upper half of a unit sphere. The vertical segment marks the rise above the base where it exists. The view can rotate without moving the selected point." :
      "The disk is open. Hollow grid points on the rim are excluded. Each grid step changes one score by a fifth.");
    draw("disk-plot",g,`${space ? "Hemisphere" : "Disk"} at ${xy}. ${status}`);
    let strip = box(8,10,250,23,"wash") + box(8,10,m*m*10,23,"paint-blue") + box(8+m*m*10,10,n*n*10,23,"paint-plum");
    for (let i=1;i<32;i++) strip += line(8+i*10,34,8+i*10,39,"tick");
    strip += path("M258 2V44","line teal") + label(258,61,25,"strong") + label(8,61,0);
    draw("strip",strip,`${m*m} plus ${n*n} compared with 25.`);
    update("disk-result",`At ${xy}, the squares use (${m*m} + ${n*n})/25 = ${25-r}/25. ${status}`,r<=0);
  };
  const arc = b => .25+Math.atan(b)/(2*Math.PI);
  const tilt = () => {
    const {m,n} = s;
    const p = m/5, q = n/5, beta = s.tilt?60:90;
    const c = s.tilt ? .5 : 0, d = Math.sqrt(1-c*c);
    const across = (q-c*p)/d;
    const a = m*m + n*n, b = 4*(a-m*n);
    const left = s.tilt ? b: a, base = s.tilt ? 75:25;
    const other = s.tilt ? a: b, denom = s.tilt ? 25:75;
    const ok = left<base, marker = ok?"fit":"reject";
    const xy = `(${fraction(m,5)}, ${fraction(n,5)})`;
    const outcome = v => v<0?"It fits.":v===0?"It lies on the excluded rim.":"It lies outside.";
    const heading = `At ${beta}° the pair ${xy} uses ${left}/${base}. ${outcome(left-base)}`;
    update("tilt-reading",heading+` At ${150-beta}° the same pair uses ${other}/${denom}. ${outcome(other-denom)}`,!ok);

    // In the last column W vanishes. The numerator is (A⁻¹)₂₂ = 1/sin² β.
    const reduce = (a,b) => b ? reduce(b,a%b) : a;
    const top = s.tilt?100:25, bottom = base-left;
    const common=reduce(top,bottom);
    const cost = s.tilt?"4/3":"1";
    say("tilt-square",ok ? `The rise costs ${cost} in squared units. It occupies ${bottom}/${base} of the total. So the squared length of y₂ is ${cost} ÷ (${bottom}/${base}) = ${fraction(top/common,bottom/common)}.` :
      `The rise must cost ${cost} in squared units. ${bottom===0?"There is no room for it at any finite length.":"The horizontal steps already need more than the whole square."}`);
    // Top view. Each target shadow specifies an entire perpendicular line.
    const X = x=>180+88*x, Y = y=>178-88*y;
    const y2 = x=>(q-c*x)/d;
    let g = dot(180,178,88,"wash") + dot(180,178,88,"edge") +
      line(X(-1.45),178,X(1.46),178,"guide") +
      line(X(-1.39*c),Y(-1.39*d),X(1.62*c/d),Y(1.62),"guide") +
      line(X(p),Y(-1.65),X(p),Y(1.65),"shadow blue") +
      line(X(-1.25),Y(y2(-1.25)),X(1.25),Y(y2(1.25)),"shadow plum") +
      arrow(180,178,X(1),Y(0),"blue") + arrow(180,178,X(c),Y(d),"plum") +
      dot(X(p),Y(0),5,"paint-blue") + dot(X(q*c),Y(q*d),5,"paint-plum") +
      label(328,184,"x₁","math paint-blue") +
      label(X(1.75*c/d),22,"x₂","math paint-plum") +
      dot(180,178,3.3,"paint-grey") + line(180,178,X(p),Y(across),"projection") +
      dot(X(p),Y(across),7,marker);
    draw("projections",g,heading+" The crossing locates the required horizontal endpoint.");

    // Map the rim (u,v) to (u, c*u+d*v). The drawn path is a sampled outline.
    const rimPoints = Array.from({length:181},(_,i)=>point(180+119*cos(i*2),178-119*(c*cos(i*2)+d*sin(i*2))));
    const rim = "M"+rimPoints.join("L")+"Z";
    g = path(rim,"sea") + line(35,178,321,178,"axes") + line(180,323,180,33,"axes") +
      path(rim,"edge") + label(337,184,"p","math") + label(180,22,"q","math") +
      line(299,174,299,182,"axes") + line(176,59,184,59,"axes") +
      label(299,201,"1","tiny") + label(161,64,"1","tiny") +
      path(`M${point(180,178-119*q)}L${point(180+119*p,178-119*q)} ${point(180+119*p,178)}`,"guide") +
      dot(180+119*p,178-119*q,7,marker);
    draw("ellipse",g,(s.tilt?"Tilted ellipse. ":"Circular region. ")+heading);
  };
  const ruler = () => {
    const a = s.stretch, j = a*a+1;
    const unit = 389/(a+1/a);
    const x = 44+unit*a, y = 235-unit/a, sumX = x+unit/a;
    let g = path("M25 235H456M44 255V23","axes");
    for (let i=1;i<=a;i++) g += line(44+i*unit,230,44+i*unit,241,"tick") + label(44+i*unit,263,i);
    g += line(44,235,433,40.5,"guide") + line(x,235,sumX,y,"guide plum") +
      arrow(44,235,x,235,"blue") + arrow(44,235,44+unit/a,y,"plum") + arrow(44,235,sumX,y,"teal") +
      label(431,y-15,"Sum","strong paint-teal") + label(44+unit/a,y-16,"y","math paint-plum") +
      dot(44,235,4,"paint-blue");
    draw("scales",g,`Plum tip (${fraction(1,a)}, ${fraction(1,a)}). Sum slope 1/${j}.`);
    say("plum-tip",`(${fraction(1,a)}, ${fraction(1,a)})`);
    say("sum-tip",`(${fraction(j,a)}, ${fraction(1,a)})`);
    say("slope","1/"+j);
    say("sum-arc",`≈ ${arc(j).toFixed(6)} turn`);
    say("stretch-result",`A slope of 1/${j} forces a² = ${j-1} and a = ${a}. ` +
        (a===1?"The two sum rays coincide.":"The sum moves closer to the blue direction."));
  };
  const seedTurn = ([a,b,c,d,e,f,h,i])=>[a,b,-h,-i,e,f,c-h,d-i];
  const seedPlan = () => {
    const {seed,spin}=s, base=seeds[seed-1];
    const rows=[base,seedTurn(base),seedTurn(seedTurn(base))];
    const values=rows[spin], num=seed+7*spin;
    const show = (v,at)=>`(${number(v[at])}, ${number(v[at+4])})`;
    const body = ["x₁","x₂","x₃","x₄","y₁","y₂","y₃","y₄"].map((key,i)=>
      `<tr class="${i%4===2?"first-pair":i%4===3?"second-pair":""}"><th scope="row">${key}</th><td>${number(base[i])}</td><td>${number(values[i])}</td></tr>`).join("");
    $("seed-values").innerHTML=`<table><caption>Four pairs · walk ${num}</caption><thead><tr><th scope="col">Step</th><th scope="col">Seed ${seed}</th><th scope="col">Row ${num}</th></tr></thead><tbody>${body}</tbody></table>`;
    const prev=rows[Math.max(0,spin-1)];
    say("seed-formula",spin ? `The blue pair ${show(prev,2)} becomes ${show(values,2)}. The plum pair ${show(prev,3)} becomes ${show(values,3)}.${spin===2?" One more turn would return to the starting row.":""}` :
      `Start with ${show(base,2)} in blue and ${show(base,3)} in plum. Predict the next blue pair, then select Once.`);
    const norm=values.reduce((n,x)=>n+x*x,0);
    say("seed-norm",`The eight squared coefficients of row ${num} add to ${norm}. To measure along its unit direction, divide each coefficient by √${norm}. The energy is then divided by ${norm}.`);
  };
  const fixed = () => {
    const row = tables.units[s.fixed-1];
    let g = box(11,7+47*(s.fixed-1),658,45,"wash");
    for (let exp=0;exp<=5;exp++) {
      const x = 79+111*exp;
      g += line(x,12,x,201,"axes") + label(x,231,["1","10","100","1k","10k","100k"][exp]);
    }
    for (const item of tables.units) {
      const at = value => 79 + 111*Math.log10(Number(value));
      const y = item.g*47 - 17, x = at(item.integer), X = at(item.unit);
      g += label(35,y+7,item.g,"strong") + line(x,y,X,y,"line teal") +
        dot(x,y,item.g===1 ? 4 : 7,"paint-blue") + (item.g===1 ? box(X-4,y-4,8,8,"paint-plum") : box(X-6,y-6,12,12,"paint-plum"));
    }
    draw("bounds",g,`Integer and unit bounds for ${s.fixed} pairs are ${row.integer} and ${row.unit}.`);
    all("table.bounds tbody tr").forEach((tr,i) => tr.classList.toggle("selected",i===s.fixed-1));
    say("bound-result",`For g = ${s.fixed}, the two certified bounds are ${row.integer} and ${row.unit}. The same matrix is recovered. Dividing a direction by its norm divides its energy by the squared norm.`);
  };
  const limits = () => {
    const b = s.near, delta = arc(b+1)-arc(b);
    say("near-a","≈ "+arc(b).toFixed(8));
    say("near-b","≈ "+arc(b+1).toFixed(8));
    say("near-gap",2*b+1);
    say("near-result",`At b = ${b} the shared arcs differ by approximately ${delta.toFixed(8)} turn. The squared lengths differ by exactly 2b + 1 = ${2*b+1}.`);
  };

  // In the comparison experiment, all individual curves are given.
  // Only the joint reading is billed. Both trials use the opening drawing.
  const equation = (t,den) => t===0 ? "1/2" :
    "1 − Φ("+number(t)+(den ? "/√2" : "")+")";
  const traces = t => {
    const x = a => 243+a*63, y = h => 243-184*h;
    let g = "";
    for (const h of [0,.5,1]) {
      g += line(x(-3),y(h),x(3),y(h),h===.5 ? "guide" : "axes");
      g += label(28,y(h)+6,h===.5?"1/2":h);
    }
    for (let j=-3;j<=3;j++) {
      g += line(x(j),243,x(j),249,"tick")+label(x(j),272,number(j));
    }
    g += label(243,299,"Cut height  t","strong");
    g += line(55,26,93,26,"line blue")+label(138,32,"Blue","strong paint-blue");
    g += line(257,26,295,26,"line plum dashed")+label(340,32,"Plum","strong paint-plum");
    for (const [i,curve] of rankCurves.entries()) {
      const samples=curve.map((r,j)=>point(x((j-96)/32),y(r))).join(" L");
      g += path("M"+samples,i===0?"line blue":"line plum dashed");
    }
    g += line(x(t),54,x(t),248,"needle");
    for (const [i,curve] of rankCurves.entries()) {
      g += dot(x(t),y(curve[96+t*32]),i===0?8:5,i===0?"paint-blue":"paint-plum");
    }
    return g;
  };
  const localRank = () => {
    const {prime:p, level:t, side, rstage:k, forecast:guess} = s;
    const dir = side===1?"Right":"Left", first = side===1?1:3;
    const cells="ABCDEFGH".slice(first,4), n=cells.length;
    const tipX = 76+53*side;
    draw("rank-tip",line(13,16,139,16,"guide")+line(76,69,76,16,"axes")+
        line(14,69,138,69,"axes")+line(tipX,16,tipX,69,"guide")+
        arrow(76,69,129,69,"blue",11)+arrow(76,69,tipX,16,"plum",11)+
        dot(76,69,3.2,"paint-grey")+label(76,97,"b = "+number(side),"strong"),
        "Blue ends at (1, 0). Plum ends at ("+number(side)+", 1).");
    const parts = ["Cut both at zero","Form the intersection","Read at "+p,"Back to the curves"];
    say("rank-what",["Individual ranks","Two zero cuts","Rational intersection","One local answer"][k]);
    say("rank-case",dir+" lean · p = "+p);
    say("rank-phase","Step "+(k+1)+" of 4");
    say("rank-action",["Look for a difference","Predict the shared part","Keep only the overlap","Read the first layer"][k]);
    say("rank-task",[
      "Move the height. Change the lean. Then change the prime. What moves the two dots?",
      "Both replies are halves. What fraction passes both tests on the same turn?",
      "Take the intersection U before sending anything to a prime. Count the common boxes on the slips.",
      "Send U to the local model at "+p+". Its size against the first layer is the one paid reply. Change the prime or the drawing to compare another run."
    ][k]);
    $("rank-range").hidden = k!==0;
    $("rank-guesses").hidden = k!==1;
    $("rank-back").disabled = k===0;
    $("rank-next").disabled = k===1 && !guess;
    say("rank-next",parts[k]);
    $("rank-inverse").hidden = k!==3;
    if (k===3) {
      const angle=180-45*n, b=Math.round(cos(angle)/sin(angle));
      say("rank-inverse","Read backwards. The angle is 180° − "+45*n+"° = "+angle+
          "°. At rise one the sideways step is "+number(b)+". With blue of length one, the sum ends at ("+(b+1)+", 1). Its squared length is "+((b+1)**2+1)+".");
    }
    say("rank-meter","Joint readings through this step · "+(k===3?1:0));
    if (k===0) {
      const at = d => equation(t,d) + (t===0 ? "" : " ≈ "+rankCurves[d][96+32*t].toFixed(6));
      say("rank-l1","Blue at height "+number(t)); say("rank-a",at(0));
      say("rank-l2","Plum at height "+number(t)); say("rank-b",at(1));
      draw("rank-plot",traces(t),"Individual ranks at "+number(t)+". Blue "+at(0)+". Plum "+at(1)+". Both drawings agree.");
      say("rank-caption","For a fixed height, read the fraction above it on each curve. The solid curve belongs to blue. The dashed curve belongs to plum. Each one stays put when you switch the lean.");
      update("rank-status",dir+" at "+p+". "+(t===0?"At zero both ranks equal 1/2.":"The longer arrow has a different curve.")+
        " Changing the lean keeps both lengths, so the entire records agree.");
      return;
    }
    // Label slots by their interior directions. Boundary points have zero mass.
    let g = "";
    const row = (j,title,fill,accept) => {
      const y = j*78;
      let r=label(232,y+22,title,"strong");
      for(let i=0;i<8;i++) {
        const x=20+53*i;
        r+=box(x,y+34,49,34,accept(i) ? "rank-cell "+fill : "paper-rule");
        r+=label(x+24.5,y+58,"ABCDEFGH"[i],accept(i)?"strong white-label":"");
      }
      return r;
    };
    g += row(0,"Blue · 4 of 8","paint-blue",i=>i<4);
    g += row(1,"Plum · 4 of 8","paint-plum",i=>i>=first && i<first+4);
    if (k===1) {
      g += label(232,207,"Which boxes pass twice?","strong")+label(232,243,"The same needle tests both arrows.");
    } else {
      g += row(2,"U · both cuts","paint-teal",i=>i>=first && i<4);
      g += label(232,276,k===2?"U is ready · no number sent":"r"+({2:"₂",3:"₃",5:"₅"})[p]+"(U) = "+n+"/8","math paint-teal");
    }
    const right = guess===n;
    const expected = guess===2 ? "1/4" : guess+"/8";
    const record = "Blue accepts A to D. Plum accepts "+(side===1?"B to E.":"D to G.");
    draw("rank-plot",g,dir+" lean. "+record+(k>1?" Shared boxes "+cells.split("").join(", ")+".":"")+(k===3?" Local rank at "+p+" is "+n+"/8.":""));
    say("rank-l1",k===3?"Subspace at "+p:"Blue at zero"); say("rank-a",k===3?"Realization of U":"1/2");
    say("rank-l2",k===3?"First relative index":"Plum at zero"); say("rank-b",k===3?n+"/8":"1/2");
    say("rank-caption",record+" The letters are successive eighths of the dial. "+(k>1?"The highlighted cells mark their common part.":"Line up the rows to compare the two tests."));
    const reply = (right?"Your prediction fits. ":"You predicted "+expected+". ")+
      "The "+dir.toLowerCase()+" lean gives "+n+"/8. "+
      (guess===2?"Multiplying the halves assumes independence. Both cuts use the same direction.":"Changing the prime preserves this answer. Changing the lean switches it.");
    update("rank-status",k===1?(guess?"Prediction recorded · "+expected+". Now make the rational intersection.":"Choose a prediction to continue."):
      k===2?"Keep "+cells.split("").join(", ")+". The drawing lets you work it out. The device has returned no joint number yet.":reply,k===3 && !right);
  };
  const benchButtons=all("#bench-choices button");
  const deskExercise = () => {
    const {route,desk,turn,probe} = s;
    const mixed = route===1, done = turn===5;
    // Only the device on the chosen route supplies a distinguishing answer.
    // Before buying the final energy both length transcripts are identical.
    const last = !mixed && done ? (desk ? 3 : 7) : null;
    const share11 = mixed ? (desk ? 1/6 : 1/3) : null;
    const firstCos = mixed ? Math.round(2*Math.cos(Math.PI-2*Math.PI*share11))/2 : null;
    const energies = [1,2,5,4,6,9];
    const e2 = (energies[5]-energies[0]-energies[4])/2;
    const n2 = Math.sqrt(energies[4]-1-e2*e2);
    const northCost = e2-n2, southCost = e2+n2;
    const cross = mixed ? 2*firstCos : done ? (last-energies[0]-energies[3])/2 : null;
    const diagram = mixed ? [
      ["x₁ at one", "1 − Φ(1)"],["x₂ at one","1 − Φ(1/√2)"],["x₁, x₂","3/8"],
      ["x₁, y₁",share11===1/3?"1/3":"1/6"],["x₁, y₂","m(1/√6)"],["x₂, y₂","5/12"]
    ] : [["x₁",1],["x₂",2],["x₁ + x₂",5],["y₁",4],["y₂",6],["x₁ + y₂",9]];
    if (last!==null) diagram.push(["x₁ + y₁",last]);
    const receipt = diagram.map(([name,value])=>`<div><dt>${name}</dt><dd>${value}</dd></div>`).join("");
    $("bench-receipt").innerHTML = `<dl class="receipt">${receipt}</dl>`;
    say("bench-bill",mixed?"6 local ranks":done?"7 squared lengths":"6 squared lengths");
    say("bench-phase",done?"Table complete":`Step ${turn+1} of 5`);
    const lengths = [
      ["How far east does y₂ go?",
       "Its square is 6. After one eastward step x₁, the square becomes 9. Subtract the two separate squares and halve the remainder.",
       ["1","2","3"],0,
       "(9 − 6 − 1)/2 = 1. The same subtraction with x₁ and x₂ gives (5 − 1 − 2)/2 = 1. That is why the first two directions meet at 45°.",
       "A squared sum includes both squares and twice the dot product. Subtract 6 and 1 before dividing by two."],
      ["Can y₂ go south?",
       "One eastward step and one rise leave 4 squares. Suppose y₂ goes two steps south. What northward step must y₁ copy? Take east minus north.",
       ["−1","1","3"],2,
       "East minus north is 1 − (−2) = 3. Three steps alone spend 9, yet y₁ has only 4 squares. This branch is impossible.",
       "Going south means the northward step is negative. Subtract that negative number from 1."],
      ["What survives?",
       "Go two north instead. The step copied to y₁ is 1 − 2 = −1. Its rises spend 1 + 1. What eastward steps of y₁ fit the four squares?",
       ["Only +1","−1 and +1","−2 and +2"],1,
       "Both signs fit. After 4 − 1 − 1 − 1 = 1 we know the square of the last step. We still lack its sign.",
       "The three known squares cost 3. Find both real numbers whose square is the remainder."],
      ["Which walk will separate the two tips?",
       "Predict on both candidate tables before asking the device. Their only different step on the paper is the eastward step of y₁.",
       ["y₁","x₁ + y₂","x₁ + y₁"],2,
       "Adding x₁ to y₁ changes the eastward step to 0 or 2. The other three squares stay the same. No new measurement yet.",
       "That walk already appears on your receipt. It must give the same reply for both candidates."],
      ["Name both predictions before buying",
       "Three squares are fixed. The new eastward step is either zero or two. What two energies do you expect?",
       ["3 and 7","3 and 5","4 and 6"],0,
       "The predictions are 3 + 0² = 3 and 3 + 2² = 7. You can now afford to ask just once.",
       "The full squared length includes the square of the eastward component."]
    ];
    const ranks = [
      ["Recover the first two arrows",
       "The first cuts convert to lengths 1 and √2. For the two x arrows subtract the shared angle, 360° × 3/8, from 180°. What angle is left?",
       ["135°","45°","90°"],1,
       "The angle is 45°. So x₂ is the diagonal of a unit square. Its dot product with x₁ is √2 times the cosine, giving 1.",
       "3/8 of a turn is the overlap. The angle between the arrows is its supplement."],
      ["Separate two overlapping shadows",
       "Write a and c for east and north on the unit y₂. Its east shadow is a = 1/√6. The 5/12 reply gives 30° and diagonal shadow √3/2. Thus a + c = √2 × √3/2 = 3/√6. Find c.",
       ["3/√6","1/√6","2/√6"],2,
       "Subtract 1/√6. The perpendicular squares use (1 + 4)/6. Adding the two raw shadow squares would count part of the eastward motion twice.",
       "The diagonal sees some east as well as north. Subtract the eastward step from the sum."],
      ["Stretch y₂ to full length",
       "The unit arrow has 1/6 of a square left for the rise. The actual rise must be one. What length makes that happen?",
       ["√6","6","√12"],0,
       "A length of √6 gives actual steps 1 east and 2 north. To y₁ transfer east minus north, 1 − 2 = −1.",
       "The rise is 1/√6 of the length. Multiply its square by the square of your proposed length."],
      ["Recover y₁",
       `The share ${share11===1/3?"1/3":"1/6"} gives a signed shadow ${number(firstCos*2)}/2. Its square uses one quarter. The other three components each cost a full square. How long is y₁?`,
       ["√3","2","4"],1,
       `Three quarters of the square equal 3. Its length is 2. Multiply the signed shadow by 2 to get the eastward step ${number(cross)}. The northward step is −1.`,
       "The three known squares make up 3/4 of the total square. Find that total, then take the positive square root."],
      ["Predict the unasked walk",
       `The squares of x₁ and y₁ are 1 and 4. Their dot product is ${number(cross)}. What squared length would x₁ + y₁ give?`,
       ["3","5","7"],cross===1?2:0,
       `1 + 4 + 2 × (${number(cross)}) = ${5+2*cross}. The device supplied exactly six ranks.`,
       "Add the two squares and twice the signed dot product. A negative product shortens the sum."]
    ];
    const task = (mixed?ranks:lengths)[Math.min(turn,4)];
    const won = !done && probe===task[3];
    const progress=turn+(won?1:0);
    const known = (stage,value) => progress>=stage?value:null;
    const dot11 = done || (mixed && progress>=4) ? cross : null;
    const yy = dot11===null ? null : dot11-3;
    const B12=known(mixed?3:1,1), B22=known(mixed?3:2,3);
    const table = [[1,known(1,1),dot11,B12],
      [known(1,1),2,dot11===null?null:dot11-1,B22],
      [dot11,dot11===null?null:dot11-1,mixed?known(4,4):4,yy],
      [B12,B22,yy,mixed?known(3,6):6]];
    $("bench-table").innerHTML=tableOf(done?"Your recovered table":"Dot products so far",table);
    say("bench-reading",done?"The two crossed products differ. x₁ · y₂ is 1, but x₂ · y₁ is "+number(dot11-1)+". Transfer a step in the tilted basis.":
      mixed?"m(c) is the shared part of a turn for a cosine c. Here m(1/√6) is about 0.31693. Φ is the bell curve’s cumulative fraction.":
      "A question mark means you have not settled this entry. The same six numbers fit both hidden tables.");
    $("bench-choices").hidden = done;
    for (const [i,btn] of benchButtons.entries()) {
      btn.textContent = task[2][i];
      btn.setAttribute("aria-pressed",i===probe);
      btn.disabled = won && i!==probe;
    }
    $("bench-back").disabled = turn===0 && probe===-1;
    $("bench-on").disabled = !done && !won;
    say("bench-on",done?"Try the other route":turn===4?(mixed?"Check the table":"Buy the seventh reply"): "Continue →");
    if (done) {
      const total = signedEnergy(table,[1,0,1,0]);
      say("bench-problem",mixed?"Six readings predict "+total:"The seventh reply is "+last);
      say("bench-task",mixed?`From two positive cuts and four intersections we know every dot product. The sum was never measured.`:
        `Subtract the separate squares and halve. (${last} − 1 − 4)/2 = ${number(cross)}. This fixes the last unknown step.`);
      update("bench-feedback",`x₁ + y₁ ends ${cross+1} east and 1 south with rises 1 and −1. Its square is ${total}. Now try the other questions on this same table.`);
      $("bench-proof").innerHTML=`<p class="small">Check the bottom block. The product of the partners is ${number(cross)} × 1 − 2 + 0 − 1 = ${number(yy)}. In the first row of the cross block, this same eastward step fixes the missing sign.</p>`;
      return;
    }
    say("bench-problem",task[0]); say("bench-task",task[1]);
    update("bench-feedback",won?task[4]:probe<0?"Choose a prediction. You can try again.":task[5],probe>=0&&!won);
    let view="";
    if (!mixed && progress>=2) {
      view=`<table class="routes"><caption>Spend the four squares of y₁</caption><thead><tr><th scope="col">y₂ goes</th><th scope="col">Copy</th><th scope="col">Left for east²</th></tr></thead><tbody>`+
        [[southCost,"South"],[northCost,"North"]].map(([step,dir])=>
          `<tr><th scope="row">${dir}</th><td>${number(step)}</td><td>4 − 2 − ${step**2} = ${number(2-step**2)}</td></tr>`).join("")+
        "</tbody></table>";
    }
    if (mixed && progress>=2) {
      view='<div class="squares" role="img" aria-label="One sixth east, four sixths north, one sixth for the rise"><span>1</span><span>4</span><span>1</span></div><p class="small">Sixths of the unit square of y₂. East gets one, north four, the rise one.</p>';
    }
    $("bench-proof").innerHTML=view;
  };
  const defaultEnergies = "1, 2, 5, 4, 6, 9";
  const freshTrace = () => {
    const input = $("energies");
    const report = (message, error=false) => update("receipt-answer",message,error);
    input.value = s.receipt || defaultEnergies;
    if (!s.receipt) return report("Predict the number of surviving tables, then trace the branches.");
    const fields = s.receipt.trim().split(/\s*,\s*|\s+/);
    if (fields.length !== 6 || fields.some(x => !/^\d{1,2}$/.test(x) || +x < 1 || +x > 50))
      return report("Use six whole numbers from 1 to 50, separated by spaces or commas.",true);
    const [a,d,r,c,e,f] = fields.map(Number);
    // B and U are twice the two known dot products. D is four times det(A).
    // Integer bounds keep every intermediate below 2^53, including N².
    const B = r-a-d, U = f-a-e, D = 4*a*d-B*B;
    const reduce = (x,y) => {
      let p = Math.abs(x), q = y;
      while (q) [p,q] = [q,p%q];
      return [x/p,y/p];
    };
    const frac = (x,y) => fraction(...reduce(x,y));
    const lines = [`1. b = ${frac(B,2)}, B₁₂ = ${frac(U,2)} (u), Δ = ${frac(D,4)}.`];
    if (D<=0) return report(lines[0]+" The first two arrows need a positive determinant.",true);
    // For t = B22 the equation is (a t − b u)² = Δ(a e − u²) − a².
    const radius = D*(4*a*e-U*U)-16*a*a;
    lines.push(`2. (a t − b u)² = ${frac(radius,16)}.`);
    if (radius<0) return report(lines.join(" ")+" No real second column. No compatible table.",true);
    const R = Math.sqrt(radius);
    if (!Number.isInteger(R))
      return report(lines.join(" ")+" An irrational root is needed. This exercise stops here without deciding how many tables survive.");
    const answers = [];
    let count = 0;
    for (const sign of R===0 ? [1] : [1,-1]) {
      const t = frac(B*U+sign*R,4*a);
      const N = D*U-sign*B*R;
      const tilt = frac(N,2*a*D);
      const [p,q] = reduce(16*a*a*(a*c*D-4*a*d)-N*N,16*a*a*D);
      const proof = `t = ${t} gives s = ${tilt}, leaving B₁₁² = ${fraction(p,q)}.`;
      if (p<0) { lines.push(proof+" Reject this branch."); continue; }
      const root = Math.sqrt(p/q);
      const predicted = p===0 ? [String(a+c)] : Number.isInteger(root)
        ? [String(a+c+2*root),String(a+c-2*root)]
        : ["+","−"].map(op=>`${a+c} ${op} 2√(${fraction(p,q)})`);
      let other = "";
      if (Number.isInteger(root)) {
        // B21=(b B11+Δs)/a, with Δs=N/(8a).
        const across = (root ? [root,-root] : [0]).map(h => frac(4*a*B*h+N,8*a*a));
        other = " By symmetry of S, B₂₁ = "+[...new Set(across)].join(" or ")+".";
      }
      answers.push(...predicted);
      count+=predicted.length;
      lines.push(proof+" The sum predicts "+predicted.join(" or ")+"."+other);
    }
    const next = count===0 ? "No compatible table." : count===1 ? "One table. Stop here."
      : new Set(answers).size===count ? `${count} tables. Ask for the squared length of x₁ + y₁.`
      : `${count} tables. This sum does not separate them. Choose another walk.`;
    report([...lines,next].join("\n"),count===0);
  };

  const switches = all("[data-set]"), sliders = all("[data-range]"), presetButtons = all("[data-preset]");
  const parts = [
    [dial,["guess","side","slot"]], [budget,["size"]], [tie,["p","t","third"]], [hiddenTip,["seal","sumGuess"]],
    [freshTrace,["receipt"]], [deskExercise,["desk","route","turn","probe"]],
    [sheets,["pair","mag","trial"]], [four,["mag","walk","pair"]], [decode,["mag","pair","step"]],
    [worksheet,["card","phase","pick"]], [disk,["m","n","camera","space"]], [tilt,["m","n","tilt"]], [ruler,["stretch"]], [fixed,["fixed"]], [seedPlan,["seed","spin"]], [limits,["near"]],
    [localRank,["side","prime","level","rstage","forecast"]]
  ];
  const render = (before={}) => {
    for (const button of switches) {
      button.setAttribute("aria-pressed",s[button.dataset.set]===+button.dataset.v);
    }
    for (const button of presetButtons) {
      button.setAttribute("aria-pressed",Object.entries(presets[button.dataset.preset]).every(([k,v]) => s[k]===v));
    }
    for (const input of sliders) {
      const k = input.dataset.range, v = s[k];
      if (+input.value!==v) input.value = v;
      const words = k==="camera" ? v+"°" : ["m","n"].includes(k) ? fraction(v,5) : number(v);
      input.setAttribute("aria-valuetext",words);
      say(k+"-out",words);
    }
    for (const [paint,keys] of parts) if (keys.some(k => s[k]!==before[k])) paint();
  };
  const snapshot = () => ({reader:{...s}});
  const change = (patch,replace=false) => {
    if (Object.keys(patch).every(k => patch[k]===s[k])) return false;
    if (("t" in patch || "p" in patch) && !("third" in patch)) patch = {...patch, third:0};
    if ("seal" in patch && !("sumGuess" in patch)) patch = {...patch, sumGuess:0};
    if ("seed" in patch && !("spin" in patch)) patch={...patch,spin:0};
    if (("route" in patch || "desk" in patch) && !("turn" in patch)) patch={...patch,turn:0,probe:-1};
    const before = s;
    s = {...s,...patch};
    render(before);
    if (replace) history.replaceState(snapshot(),"");
    else history.pushState(snapshot(),"");
    return true;
  };
  for (const button of switches) {
    button.addEventListener("click",() => {
      const {set:key, v} = button.dataset;
      change({[key]:+v, ...(key==="guess" ? {side:v==="-1"?-1:1} : {})});
    });
  }
  for (const button of presetButtons) button.addEventListener("click",() => change(presets[button.dataset.preset]));
  for (const input of sliders) {
    let changing = false;
    input.addEventListener("input",() => {
      changing = change({[input.dataset.range]:+input.value},changing) || changing;
    });
    for (const event of ["blur","change","pointerup","pointercancel"]) {
      input.addEventListener(event,() => {changing=false;});
    }
  }
  $("receipt-form").onsubmit = event => {
    event.preventDefault();
    if (!change({receipt:$("energies").value || " "})) freshTrace();
  };
  $("energies").oninput = () => update("receipt-answer","New readings. Predict the count, then trace the branches.");
  $("restore-energies").onclick = () => { if (!change({receipt:null})) freshTrace(); };
  const goToStep = patch => {
    if (!change(patch)) return;
    const showReceipt = s.turn===5 || s.turn===0;
    const area=showReceipt ? document.querySelector(".bench-head") : $("bench-action");
    area.focus({preventScroll:true});
    if (showReceipt || area.getBoundingClientRect().top < 0 || area.getBoundingClientRect().bottom>innerHeight) {
      area.scrollIntoView({block:"start"});
    }
  };
  for (const [i,btn] of benchButtons.entries()) btn.onclick = () => change({probe:i});
  $("bench-retry").onclick = () => goToStep({turn:0,probe:-1});
  $("bench-back").onclick = () => goToStep({turn:Math.max(0,s.turn-1),probe:-1});
  $("bench-on").onclick = () => goToStep(s.turn===5 ? {route:1-s.route} : {turn:s.turn+1,probe:-1});
  for (const [i,button] of choiceButtons.entries()) button.onclick = () => change({pick:i});
  $("again").onclick = () => change({phase:0,pick:-1});
  $("another").onclick = () => change({card:(s.card+1)%envelopeOrder.length,phase:0,pick:-1});
  $("step-back").onclick = () => change({phase:Math.max(0,s.phase-1),pick:-1});
  $("step-on").onclick = () => {
    if(change({phase:Math.min(4,s.phase+1),pick:-1})) choiceButtons[0].focus({preventScroll:true});
  };
  const showRankTrial = () => {
    const panel=document.querySelector(".rank-lab");
    if (innerWidth<=800 && panel.getBoundingClientRect().top < -140) panel.scrollIntoView();
  };
  $("rank-back").onclick = () => {
    change({rstage:Math.max(0,s.rstage-1)});
    showRankTrial();
  };
  $("rank-next").onclick = () => {
    const k = (s.rstage+1)%4;
    change(k===0?{rstage:k,forecast:0}:{rstage:k});
    if (k===1 && !s.forecast) $("rank-guesses").querySelector("button").focus({preventScroll:true});
    if (document.activeElement?.matches(":focus-visible")) return;
    showRankTrial();
  };
  $("flip-s").onclick = () => change({pair:s.pair^2});
  $("flip-u").onclick = () => change({pair:s.pair^1});
  $("previous").onclick = () => change({step:Math.max(0,s.step-1)});
  $("next").onclick = () => change({step:Math.min(3,s.step+1)});
  const diskPlot = $("disk-plot");
  let drag;
  function move(event) {
    if (!drag || drag.id!==event.pointerId) return;
    const {x,y} = new DOMPoint(event.clientX,event.clientY).matrixTransform(diskPlot.getScreenCTM().inverse());
    if (drag.x===undefined) drag.x = x;
    const update = s.space ?
      {camera:((drag.angle+Math.round((x-drag.x)*.9))%360+360)%360} :
      {m:clamp(Math.round((x-210)/30.2),-4,4), n:clamp(Math.round((191-y)/30.2),-4,4)};
    drag.changed = change(update,drag.changed) || drag.changed;
  }
  diskPlot.addEventListener("pointerdown",event => {
    if (event.button!==0 || drag) return;
    diskPlot.setPointerCapture(event.pointerId);
    drag = {id:event.pointerId,angle:s.camera,changed:false};
    move(event);
  });
  diskPlot.addEventListener("pointermove",move);
  diskPlot.addEventListener("lostpointercapture",event => {
    if (drag && event.pointerId===drag.id) drag=null;
  });
  document.querySelector(".reset").onclick = () => {
    change(start);
    freshTrace();
    for (const item of all("details")) item.open=false;
  };

  // Each named destination and each completed edit has its own restorable state.
  // A single drag replaces its intermediate positions in the browser history.
  for (const link of all('a[href^="#"]')) link.addEventListener("click",event => {
    if (event.defaultPrevented || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
    const section = $(link.hash.slice(1));
    if (!section) return;
    event.preventDefault();
    if (link.id==="inspect") {
      const item = caseRow(), before = s, mag = Math.abs(item.u);
      const pair = tables.four.filter(v=>Math.abs(v.u)===mag).indexOf(item);
      s = {...s, mag, pair, trial:1, walk:2, step:3};
      render(before);
    }
    if (location.hash!==link.hash || link.id==="inspect") history.pushState(snapshot(),"",link.hash);
    section.focus({preventScroll:true});
    section.scrollIntoView();
  });
  let openedForPrint = [];
  window.addEventListener("beforeprint",() => {
    openedForPrint = all("details:not([open])");
    for (const item of openedForPrint) item.open=true;
  });
  window.addEventListener("afterprint",() => {
    for (const item of openedForPrint) item.open=false;
    openedForPrint=[];
  });
  function restore(state) {
    if (state?.reader) s = {...start,...state.reader};
    else history.replaceState(snapshot(),"");
    render();
  }
  window.addEventListener("popstate",event => restore(event.state));
  window.addEventListener("pageshow",() => restore(history.state));
  restore(history.state);
  document.documentElement.classList.add("enhanced");
})();
