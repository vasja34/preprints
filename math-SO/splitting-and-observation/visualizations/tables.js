"use strict";
const splittingData = Object.freeze({
  exercises: {
    trade: {hands:["CC"], puzzle:"CC", note:"", warning:false},
    scan: {word:"BCABA", origin:"C", extra:false},
    count: {seed:"BB", turns:0},
    copy: {recipe:"BAA", data:"BB", prediction:"", showCopy:false},
    boxes: {x:"A", y:"A", side:"C", detector:"zero", readBox:false, showBox:false},
    partners: {u:"C", v:"AA", offered:"AAAA", customSide:"", edgeGuess:"", testPair:false},
    labels: {probe:"A", sealed:"desk", choice:"", maker:false}
  },
  changes: {
    startAA: {word:"BCABA",origin:"AA",extra:false},
    lastB: {word:"BCABB",origin:"C",extra:false},
    repeat: {seed:"AB"}, oneA:{seed:"A"},
    swap: {recipe:"BAB",data:"BB",prediction:"",showCopy:false},
    bare: {side:"C", readBox:false,showBox:false},
    addB: {side:"B",readBox:false,showBox:false},
    receipt:{x:"BAA",y:"BB",side:"BB",detector:"zero",readBox:false,showBox:false},
    near:{u:"C",v:"A",offered:"AA"},
    distant:{u:"AA",v:"AAAAA",offered:"AAAA"},
    same:{u:"A",v:"AC",offered:"A"},
    groupFirst:{u:"C",v:"AA",offered:"AAAA"},
    groupSecond:{u:"C",v:"AAAAA",offered:"AAAAAAAAAA"}
  },
  examples:{
    desk:{table:"B", detector:"zero", explanation:"only C lights"},
    further:{table:"A", detector:"third", explanation:"only AAA lights"},
    steady:{table:"B", detector:"toggle", explanation:"a switch starts off and flips at A or B"},
    four:{table:"A",detector:"quartet",explanation:"C and complete groups of four like letters light"}
  }
});
