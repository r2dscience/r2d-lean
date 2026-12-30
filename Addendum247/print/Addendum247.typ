
#set document(title: "R²D Addendum 247 — Arithmetic Reciprocity and the Compatibility of Addition and Multiplication", author: "Josh E. Baker", keywords: ("R²D", "Dirichlet characters", "arithmetic reciprocity", "multiplicity", "Lean"))
#let ink = rgb("#152D41")
#let muted = rgb("#4B6475")
#let aqua = rgb("#036D69")
#let linecol = rgb("#B9CED0")
#let soft = rgb("#EAF5F3")
#let sans = "IBM Plex Sans"
#set page(width: 612pt, height: 792pt, margin: (x: 54pt, top: 65pt, bottom: 57pt),
 header-ascent: 12pt, footer-descent: 14pt,
 header: [
  #set text(font: sans, size: 8.6pt, weight: "semibold", tracking: 0.85pt, fill: muted)
  #text(fill: aqua, weight: "bold")[R²D] #h(6pt) / #h(6pt) ADDENDUM 247 #h(1fr) ARITHMETIC RECIPROCITY
  #v(3pt)
  #line(length:100%,stroke:0.65pt+linecol)
 ],
 footer: [
  #line(length:100%,stroke:0.6pt+linecol)
  #v(1pt)
  #set text(font: sans, size: 8.8pt, fill: muted)
  Josh E. Baker #h(5pt) · #h(5pt) December 29, 2026 #h(1fr) Canon publication #h(13pt)
  #text(weight:"bold", fill:aqua)[#context counter(page).display("1 / 1", both:true)]
 ])
#set text(font: "Libertinus Serif", size: 12.1pt, fill: ink, lang: "en", hyphenate: false)
#set par(justify: false, leading: 0.61em, spacing: 1.07em)
#show link: set text(fill: aqua)
#show strong: set text(fill: ink, weight: "bold")
#show math.equation.where(block:true): set block(above: 13pt, below: 13pt)
#show heading: set text(font: sans, weight: "bold",fill: ink)
#show heading.where(level: 2): it => {
  block(width:100%,above:13pt,below:15pt)[#set text(size:18.2pt)
  #set par(leading: 7pt)
  #it.body]
}
#show heading.where(level: 3): it => {
  block(width:100%,above:15pt,below:10pt)[#text(size:13pt,fill:aqua)[#it.body]]
}
#show table: set text(font:sans, size: 10.55pt)
#set table(stroke: (x,y) => (bottom: 0.5pt + linecol), fill: (x,y) => if y==0 {ink} else if calc.odd(y) {soft} else {white})
#show table.cell.where(y:0): set text(fill:white, weight:"bold")
#show figure: set block(above: 8pt, below: 8pt)
#set enum(spacing: 5pt)
#block(width:100%,below:11pt)[#set text(font:sans, weight:"bold", size:21.4pt)
#set par(leading: 7pt)
Arithmetic Reciprocity and the \
Compatibility of Addition and Multiplication]
#text(font:sans,size:10.5pt, fill:muted)[#strong[Josh E. Baker] #h(4pt) · #h(4pt) December 29, 2026 #h(4pt) · #h(4pt) Canon publication]
#v(3pt)

#set text(size:11.95pt)
#strong[A count of arrangements can give the exact value of a harmonic.] Count the ways one motor can be bound and the ways two can be bound. Retain only whether each count is even or odd. Together those two distinctions determine a sine wave at every integer and the arithmetic action of every odd prime on the fourth roots of unity.

This is the simplest setting of Langlands reciprocity. We extend the counting argument to all finite-order rank-one characters over the rationals. The result identifies precisely when a multiplicative reading can be recovered from a fixed finite set of the multiplicity comparisons in Addendum 246. It also explains how every finite sample of primes can agree with a genuine character while the complete set of primes rules out every character.

=== 247.1. A harmonic in the count of arrangements
<a-harmonic-in-the-count-of-arrangements>
In my #link("https://doi.org/10.1021/acs.langmuir.2c01622")[#emph[Langmuir] paper \(2022), p.~15909];, the multiplicity of an occupancy with $k$ of $n$ binary motors bound is $W_n (k) = binom(n, k)$ when every choice of the $k$ motors is admitted. The occupancy defines what counts as the same One. The multiplicity counts its compatible realizations.

Take five motors. One bound motor can be realized in five ways. Two bound motors can be realized in ten. The first count is odd and the second is even. Now repeat those two counts for six, seven and eight motors.

#figure(
align(center)[#table(
  columns: (1fr,1.5fr,1.5fr,1fr),
  align: (col, row) => (center,center,center,center,).at(col),
  inset: (x: 7pt,y:5.5pt),
  [Motors $n$], [One bound $W_n (1)$], [Two bound $W_n (2)$], [Reading],
  [5],
  [5],
  [10],
  [$+ 1$],
  [6],
  [6],
  [15],
  [$0$],
  [7],
  [7],
  [21],
  [$- 1$],
  [8],
  [8],
  [28],
  [$0$],
)]
)

An even first count gives zero. An odd first count gives a sign, positive for an even second count and negative for an odd one. For every nonnegative integer $n$,

$ #box(stroke: 0.45pt + linecol, fill:soft, radius: 3pt, inset: (x: 12pt, y:6pt), [$ ( W_n (1) med mod med 2 ) (- 1)^(W_n (2)) = sin (frac(pi n, 2)) = chi_4 (n) . $]) #h(2em) (247.1) $

#block(width:100%, height: 89pt, above:8pt, below:8pt)[
#place(top+left, dx: 34.00pt, dy: 10.00pt, line(length:415pt,stroke:0.6pt + linecol))
#place(top+left, dx: 2.50pt, dy: 6.60pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[+1])))
#place(top+left, dx: 34.00pt, dy: 34.00pt, line(length:415pt,stroke:0.6pt + muted))
#place(top+left, dx: 2.50pt, dy: 30.60pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[0])))
#place(top+left, dx: 34.00pt, dy: 58.00pt, line(length:415pt,stroke:0.6pt + linecol))
#place(top+left, dx: 2.50pt, dy: 54.60pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[−1])))
#place(top+left, dx: 20.50pt, dy: 67.00pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[0])))
#place(top+left, dx: 34.00pt, dy: 9.00pt, line(end:(0pt,50pt),stroke:0.45pt + linecol))
#place(top+left, dx: 55.08pt, dy: 67.00pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[1])))
#place(top+left, dx: 89.67pt, dy: 67.00pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[2])))
#place(top+left, dx: 124.25pt, dy: 67.00pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[3])))
#place(top+left, dx: 158.83pt, dy: 67.00pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[4])))
#place(top+left, dx: 172.33pt, dy: 9.00pt, line(end:(0pt,50pt),stroke:0.45pt + linecol))
#place(top+left, dx: 193.42pt, dy: 67.00pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[5])))
#place(top+left, dx: 228.00pt, dy: 67.00pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[6])))
#place(top+left, dx: 262.58pt, dy: 67.00pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[7])))
#place(top+left, dx: 297.17pt, dy: 67.00pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[8])))
#place(top+left, dx: 310.67pt, dy: 9.00pt, line(end:(0pt,50pt),stroke:0.45pt + linecol))
#place(top+left, dx: 331.75pt, dy: 67.00pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[9])))
#place(top+left, dx: 366.33pt, dy: 67.00pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[10])))
#place(top+left, dx: 400.92pt, dy: 67.00pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[11])))
#place(top+left, dx: 435.50pt, dy: 67.00pt, box(width:27pt,align(center,text(font:sans,size:9.5pt,fill:muted)[12])))
#place(top+left, dx: 449.00pt, dy: 9.00pt, line(end:(0pt,50pt),stroke:0.45pt + linecol))
#place(top+left, dx: 451.00pt, dy: 67.00pt, box(width:48pt,align(center,text(font:sans,size:9.5pt,fill:muted)[motors])))
#place(top+left, dx: 0.00pt, dy: 0.00pt, polygon(fill:none,stroke:none,(0pt,0pt),(0pt,0pt),(1pt,1pt)))
#place(top+left, curve(stroke:1.15pt + aqua,curve.move((34pt,34pt)),..((34.000pt,34.000pt), (34.961pt,32.953pt), (35.921pt,31.908pt), (36.882pt,30.867pt), (37.843pt,29.832pt), (38.803pt,28.805pt), (39.764pt,27.788pt), (40.725pt,26.783pt), (41.685pt,25.792pt), (42.646pt,24.816pt), (43.606pt,23.857pt), (44.567pt,22.918pt), (45.528pt,22.000pt), (46.488pt,21.105pt), (47.449pt,20.234pt), (48.410pt,19.390pt), (49.370pt,18.573pt), (50.331pt,17.786pt), (51.292pt,17.029pt), (52.252pt,16.305pt), (53.213pt,15.615pt), (54.174pt,14.960pt), (55.134pt,14.340pt), (56.095pt,13.759pt), (57.056pt,13.215pt), (58.016pt,12.712pt), (58.977pt,12.249pt), (59.938pt,11.827pt), (60.898pt,11.447pt), (61.859pt,11.111pt), (62.819pt,10.818pt), (63.780pt,10.569pt), (64.741pt,10.365pt), (65.701pt,10.205pt), (66.662pt,10.091pt), (67.623pt,10.023pt), (68.583pt,10.000pt), (69.544pt,10.023pt), (70.505pt,10.091pt), (71.465pt,10.205pt), (72.426pt,10.365pt), (73.387pt,10.569pt), (74.347pt,10.818pt), (75.308pt,11.111pt), (76.269pt,11.447pt), (77.229pt,11.827pt), (78.190pt,12.249pt), (79.150pt,12.712pt), (80.111pt,13.215pt), (81.072pt,13.759pt), (82.032pt,14.340pt), (82.993pt,14.960pt), (83.954pt,15.615pt), (84.914pt,16.305pt), (85.875pt,17.029pt), (86.836pt,17.786pt), (87.796pt,18.573pt), (88.757pt,19.390pt), (89.718pt,20.234pt), (90.678pt,21.105pt), (91.639pt,22.000pt), (92.600pt,22.918pt), (93.560pt,23.857pt), (94.521pt,24.816pt), (95.481pt,25.792pt), (96.442pt,26.783pt), (97.403pt,27.788pt), (98.363pt,28.805pt), (99.324pt,29.832pt), (100.285pt,30.867pt), (101.245pt,31.908pt), (102.206pt,32.953pt), (103.167pt,34.000pt), (104.127pt,35.047pt), (105.088pt,36.092pt), (106.049pt,37.133pt), (107.009pt,38.168pt), (107.970pt,39.195pt), (108.931pt,40.212pt), (109.891pt,41.217pt), (110.852pt,42.208pt), (111.812pt,43.184pt), (112.773pt,44.143pt), (113.734pt,45.082pt), (114.694pt,46.000pt), (115.655pt,46.895pt), (116.616pt,47.766pt), (117.576pt,48.610pt), (118.537pt,49.427pt), (119.498pt,50.214pt), (120.458pt,50.971pt), (121.419pt,51.695pt), (122.380pt,52.385pt), (123.340pt,53.040pt), (124.301pt,53.660pt), (125.262pt,54.241pt), (126.222pt,54.785pt), (127.183pt,55.288pt), (128.144pt,55.751pt), (129.104pt,56.173pt), (130.065pt,56.553pt), (131.025pt,56.889pt), (131.986pt,57.182pt), (132.947pt,57.431pt), (133.907pt,57.635pt), (134.868pt,57.795pt), (135.829pt,57.909pt), (136.789pt,57.977pt), (137.750pt,58.000pt), (138.711pt,57.977pt), (139.671pt,57.909pt), (140.632pt,57.795pt), (141.593pt,57.635pt), (142.553pt,57.431pt), (143.514pt,57.182pt), (144.475pt,56.889pt), (145.435pt,56.553pt), (146.396pt,56.173pt), (147.356pt,55.751pt), (148.317pt,55.288pt), (149.278pt,54.785pt), (150.238pt,54.241pt), (151.199pt,53.660pt), (152.160pt,53.040pt), (153.120pt,52.385pt), (154.081pt,51.695pt), (155.042pt,50.971pt), (156.002pt,50.214pt), (156.963pt,49.427pt), (157.924pt,48.610pt), (158.884pt,47.766pt), (159.845pt,46.895pt), (160.806pt,46.000pt), (161.766pt,45.082pt), (162.727pt,44.143pt), (163.688pt,43.184pt), (164.648pt,42.208pt), (165.609pt,41.217pt), (166.569pt,40.212pt), (167.530pt,39.195pt), (168.491pt,38.168pt), (169.451pt,37.133pt), (170.412pt,36.092pt), (171.373pt,35.047pt), (172.333pt,34.000pt), (173.294pt,32.953pt), (174.255pt,31.908pt), (175.215pt,30.867pt), (176.176pt,29.832pt), (177.137pt,28.805pt), (178.097pt,27.788pt), (179.058pt,26.783pt), (180.019pt,25.792pt), (180.979pt,24.816pt), (181.940pt,23.857pt), (182.900pt,22.918pt), (183.861pt,22.000pt), (184.822pt,21.105pt), (185.782pt,20.234pt), (186.743pt,19.390pt), (187.704pt,18.573pt), (188.664pt,17.786pt), (189.625pt,17.029pt), (190.586pt,16.305pt), (191.546pt,15.615pt), (192.507pt,14.960pt), (193.468pt,14.340pt), (194.428pt,13.759pt), (195.389pt,13.215pt), (196.350pt,12.712pt), (197.310pt,12.249pt), (198.271pt,11.827pt), (199.231pt,11.447pt), (200.192pt,11.111pt), (201.153pt,10.818pt), (202.113pt,10.569pt), (203.074pt,10.365pt), (204.035pt,10.205pt), (204.995pt,10.091pt), (205.956pt,10.023pt), (206.917pt,10.000pt), (207.877pt,10.023pt), (208.838pt,10.091pt), (209.799pt,10.205pt), (210.759pt,10.365pt), (211.720pt,10.569pt), (212.681pt,10.818pt), (213.641pt,11.111pt), (214.602pt,11.447pt), (215.562pt,11.827pt), (216.523pt,12.249pt), (217.484pt,12.712pt), (218.444pt,13.215pt), (219.405pt,13.759pt), (220.366pt,14.340pt), (221.326pt,14.960pt), (222.287pt,15.615pt), (223.248pt,16.305pt), (224.208pt,17.029pt), (225.169pt,17.786pt), (226.130pt,18.573pt), (227.090pt,19.390pt), (228.051pt,20.234pt), (229.012pt,21.105pt), (229.972pt,22.000pt), (230.933pt,22.918pt), (231.894pt,23.857pt), (232.854pt,24.816pt), (233.815pt,25.792pt), (234.775pt,26.783pt), (235.736pt,27.788pt), (236.697pt,28.805pt), (237.657pt,29.832pt), (238.618pt,30.867pt), (239.579pt,31.908pt), (240.539pt,32.953pt), (241.500pt,34.000pt), (242.461pt,35.047pt), (243.421pt,36.092pt), (244.382pt,37.133pt), (245.343pt,38.168pt), (246.303pt,39.195pt), (247.264pt,40.212pt), (248.225pt,41.217pt), (249.185pt,42.208pt), (250.146pt,43.184pt), (251.106pt,44.143pt), (252.067pt,45.082pt), (253.028pt,46.000pt), (253.988pt,46.895pt), (254.949pt,47.766pt), (255.910pt,48.610pt), (256.870pt,49.427pt), (257.831pt,50.214pt), (258.792pt,50.971pt), (259.752pt,51.695pt), (260.713pt,52.385pt), (261.674pt,53.040pt), (262.634pt,53.660pt), (263.595pt,54.241pt), (264.556pt,54.785pt), (265.516pt,55.288pt), (266.477pt,55.751pt), (267.438pt,56.173pt), (268.398pt,56.553pt), (269.359pt,56.889pt), (270.319pt,57.182pt), (271.280pt,57.431pt), (272.241pt,57.635pt), (273.201pt,57.795pt), (274.162pt,57.909pt), (275.123pt,57.977pt), (276.083pt,58.000pt), (277.044pt,57.977pt), (278.005pt,57.909pt), (278.965pt,57.795pt), (279.926pt,57.635pt), (280.887pt,57.431pt), (281.847pt,57.182pt), (282.808pt,56.889pt), (283.769pt,56.553pt), (284.729pt,56.173pt), (285.690pt,55.751pt), (286.650pt,55.288pt), (287.611pt,54.785pt), (288.572pt,54.241pt), (289.532pt,53.660pt), (290.493pt,53.040pt), (291.454pt,52.385pt), (292.414pt,51.695pt), (293.375pt,50.971pt), (294.336pt,50.214pt), (295.296pt,49.427pt), (296.257pt,48.610pt), (297.218pt,47.766pt), (298.178pt,46.895pt), (299.139pt,46.000pt), (300.100pt,45.082pt), (301.060pt,44.143pt), (302.021pt,43.184pt), (302.981pt,42.208pt), (303.942pt,41.217pt), (304.903pt,40.212pt), (305.863pt,39.195pt), (306.824pt,38.168pt), (307.785pt,37.133pt), (308.745pt,36.092pt), (309.706pt,35.047pt), (310.667pt,34.000pt), (311.627pt,32.953pt), (312.588pt,31.908pt), (313.549pt,30.867pt), (314.509pt,29.832pt), (315.470pt,28.805pt), (316.431pt,27.788pt), (317.391pt,26.783pt), (318.352pt,25.792pt), (319.312pt,24.816pt), (320.273pt,23.857pt), (321.234pt,22.918pt), (322.194pt,22.000pt), (323.155pt,21.105pt), (324.116pt,20.234pt), (325.076pt,19.390pt), (326.037pt,18.573pt), (326.998pt,17.786pt), (327.958pt,17.029pt), (328.919pt,16.305pt), (329.880pt,15.615pt), (330.840pt,14.960pt), (331.801pt,14.340pt), (332.762pt,13.759pt), (333.722pt,13.215pt), (334.683pt,12.712pt), (335.644pt,12.249pt), (336.604pt,11.827pt), (337.565pt,11.447pt), (338.525pt,11.111pt), (339.486pt,10.818pt), (340.447pt,10.569pt), (341.407pt,10.365pt), (342.368pt,10.205pt), (343.329pt,10.091pt), (344.289pt,10.023pt), (345.250pt,10.000pt), (346.211pt,10.023pt), (347.171pt,10.091pt), (348.132pt,10.205pt), (349.093pt,10.365pt), (350.053pt,10.569pt), (351.014pt,10.818pt), (351.975pt,11.111pt), (352.935pt,11.447pt), (353.896pt,11.827pt), (354.856pt,12.249pt), (355.817pt,12.712pt), (356.778pt,13.215pt), (357.738pt,13.759pt), (358.699pt,14.340pt), (359.660pt,14.960pt), (360.620pt,15.615pt), (361.581pt,16.305pt), (362.542pt,17.029pt), (363.502pt,17.786pt), (364.463pt,18.573pt), (365.424pt,19.390pt), (366.384pt,20.234pt), (367.345pt,21.105pt), (368.306pt,22.000pt), (369.266pt,22.918pt), (370.227pt,23.857pt), (371.188pt,24.816pt), (372.148pt,25.792pt), (373.109pt,26.783pt), (374.069pt,27.788pt), (375.030pt,28.805pt), (375.991pt,29.832pt), (376.951pt,30.867pt), (377.912pt,31.908pt), (378.873pt,32.953pt), (379.833pt,34.000pt), (380.794pt,35.047pt), (381.755pt,36.092pt), (382.715pt,37.133pt), (383.676pt,38.168pt), (384.637pt,39.195pt), (385.597pt,40.212pt), (386.558pt,41.217pt), (387.519pt,42.208pt), (388.479pt,43.184pt), (389.440pt,44.143pt), (390.400pt,45.082pt), (391.361pt,46.000pt), (392.322pt,46.895pt), (393.282pt,47.766pt), (394.243pt,48.610pt), (395.204pt,49.427pt), (396.164pt,50.214pt), (397.125pt,50.971pt), (398.086pt,51.695pt), (399.046pt,52.385pt), (400.007pt,53.040pt), (400.968pt,53.660pt), (401.928pt,54.241pt), (402.889pt,54.785pt), (403.850pt,55.288pt), (404.810pt,55.751pt), (405.771pt,56.173pt), (406.731pt,56.553pt), (407.692pt,56.889pt), (408.653pt,57.182pt), (409.613pt,57.431pt), (410.574pt,57.635pt), (411.535pt,57.795pt), (412.495pt,57.909pt), (413.456pt,57.977pt), (414.417pt,58.000pt), (415.377pt,57.977pt), (416.338pt,57.909pt), (417.299pt,57.795pt), (418.259pt,57.635pt), (419.220pt,57.431pt), (420.181pt,57.182pt), (421.141pt,56.889pt), (422.102pt,56.553pt), (423.062pt,56.173pt), (424.023pt,55.751pt), (424.984pt,55.288pt), (425.944pt,54.785pt), (426.905pt,54.241pt), (427.866pt,53.660pt), (428.826pt,53.040pt), (429.787pt,52.385pt), (430.748pt,51.695pt), (431.708pt,50.971pt), (432.669pt,50.214pt), (433.630pt,49.427pt), (434.590pt,48.610pt), (435.551pt,47.766pt), (436.512pt,46.895pt), (437.472pt,46.000pt), (438.433pt,45.082pt), (439.394pt,44.143pt), (440.354pt,43.184pt), (441.315pt,42.208pt), (442.275pt,41.217pt), (443.236pt,40.212pt), (444.197pt,39.195pt), (445.157pt,38.168pt), (446.118pt,37.133pt), (447.079pt,36.092pt), (448.039pt,35.047pt), (449.000pt,34.000pt),).map(pt=>curve.line(pt))))
#place(top+left, dx: 30.65pt, dy: 30.65pt, circle(radius:3.35pt, fill: ink, stroke:0.75pt + white))
#place(top+left, dx: 65.23pt, dy: 6.65pt, circle(radius:3.35pt, fill: ink, stroke:0.75pt + white))
#place(top+left, dx: 99.82pt, dy: 30.65pt, circle(radius:3.35pt, fill: ink, stroke:0.75pt + white))
#place(top+left, dx: 134.40pt, dy: 54.65pt, circle(radius:3.35pt, fill: ink, stroke:0.75pt + white))
#place(top+left, dx: 168.98pt, dy: 30.65pt, circle(radius:3.35pt, fill: ink, stroke:0.75pt + white))
#place(top+left, dx: 203.57pt, dy: 6.65pt, circle(radius:3.35pt, fill: ink, stroke:0.75pt + white))
#place(top+left, dx: 238.15pt, dy: 30.65pt, circle(radius:3.35pt, fill: ink, stroke:0.75pt + white))
#place(top+left, dx: 272.73pt, dy: 54.65pt, circle(radius:3.35pt, fill: ink, stroke:0.75pt + white))
#place(top+left, dx: 307.32pt, dy: 30.65pt, circle(radius:3.35pt, fill: ink, stroke:0.75pt + white))
#place(top+left, dx: 341.90pt, dy: 6.65pt, circle(radius:3.35pt, fill: ink, stroke:0.75pt + white))
#place(top+left, dx: 376.48pt, dy: 30.65pt, circle(radius:3.35pt, fill: ink, stroke:0.75pt + white))
#place(top+left, dx: 411.07pt, dy: 54.65pt, circle(radius:3.35pt, fill: ink, stroke:0.75pt + white))
#place(top+left, dx: 445.65pt, dy: 30.65pt, circle(radius:3.35pt, fill: ink, stroke:0.75pt + white))
]

Here $n$ counts available motors. The harmonic describes how the reading changes with that count. No oscillation of a muscle in time is assumed.


#pagebreak()
#set text(size:11.9pt)
#text(font:sans,tracking:0.6pt,fill:aqua,size:10pt,weight:"bold")[§ 247.2]

== The four distinctions behind three answers
<the-four-distinctions-behind-three-answers>
#strong[The same zero occurs in two different places.] At six motors the next reading is negative. At eight the next reading is positive. A record that reports only zero loses a distinction needed to count forward.

The two multiplicities retain it. The first parity gives the last binary digit of $n$. The second gives the next digit, since

$ binom(n, 1) med mod med 2 = n med mod med 2 , #h(2em) binom(n, 2) med mod med 2 = ⌊n / 2⌋ med mod med 2 . $

The second identity follows by writing $n = 2 q$ or $2 q + 1$. In both cases $binom(n, 2)$ is $q$ times an odd integer. The two parities therefore specify the position in a four-place cycle.

#figure(
align(center)[#table(
  columns: (1.1fr,2.4fr,0.9fr,0.8fr,0.8fr),
  align: (col, row) => (center,center,center,center,center,).at(col),
  inset: (x: 7pt,y:5.5pt),
  [$n med mod med 4$], [Parities of singles and pairs], [$i^n$], [Now], [Next],
  [0],
  [even, even],
  [$1$],
  [$0$],
  [$+ 1$],
  [1],
  [odd, even],
  [$i$],
  [$+ 1$],
  [$0$],
  [2],
  [even, odd],
  [$- 1$],
  [$0$],
  [$- 1$],
  [3],
  [odd, odd],
  [$- i$],
  [$- 1$],
  [$0$],
)]
)

The imaginary part of $i^n$ is $sin (pi n \/ 2)$. This proves \(247.1). The last two columns together distinguish all four positions.

=== Addition advances the count. Multiplication acts on the cycle.
<addition-advances-the-count.-multiplication-acts-on-the-cycle.>
Adding one advances one position. Multiplying the count by three sends position 1 to 3 and position 3 to 1. Applying that multiplication twice restores the entire cycle because $3^2 equiv 1 med \( mod med 4 \)$.

On odd counts, multiplication either preserves or reverses the sign. If either factor is even, the product is even. Hence for all positive $a , b$,

$ chi_4 (a b) = chi_4 (a) chi_4 (b) . $

For an odd prime $p$, arithmetic Frobenius on the field $bb(Q) (i)$ sends $i$ to $i^p$. It fixes $i$ at primes congruent to 1 modulo 4 and sends it to $- i$ at primes congruent to 3. Thus

$ "Frob"_p (i) = chi_4 (p) i . #h(2em) (247.2) $

Here the sign read from the two multiplicities tells us which arithmetic transformation occurs. This is a concrete instance of #link("https://math.mit.edu/classes/18.785/2015fa/LectureNotes20.pdf#page=2")[cyclotomic reciprocity];.

=== Two descriptions of the same distinctions
<two-descriptions-of-the-same-distinctions>
#link("https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-217-what-must-different-intelligences-agree-upon.md")[Addendum 217] gives the general principle. If $A (x) = A (y)$ exactly when $B (x) = B (y)$, the assignment $A (x) arrow.r.bar B (x)$ is well defined and invertible on the values actually attained. Every replacement that respects this classification gives corresponding changes in the two descriptions. Here, on odd counts, the images of $i$ and the two signs distinguish precisely the same cases.


#pagebreak()
#set text(size:12.25pt)
#text(font:sans,tracking:0.6pt,fill:aqua,size:10pt,weight:"bold")[§ 247.3]

== The exact finite recurrence criterion
<the-exact-finite-recurrence-criterion>
#link("https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-171-what-counts-as-one-replacement.md")[Addendum 171] distinguishes replacement from an occurrence. #link("https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-172-what-does-multiplication-preserve.md")[Addendum 172] identifies what a common conversion must preserve across counts. Here we give those operations a specific arithmetic representation.

Let $F$ be a complex-valued reading of positive integers. Require

$ F (1) = 1 , #h(2em) F (a b) = F (a) F (b) quad upright("for all ") a , b gt.eq 1 . #h(2em) (247.3) $

The second equality includes factors that have primes in common. This is complete multiplicativity. It is an assumption of the arithmetic model. A reading can satisfy it without taking only finitely many values.

Call $P_n$ the #strong[continuation] from $n$. It gives the present answer and every answer obtained by advancing the count one occurrence at a time.

$ P_n = #scale(x: 120%, y: 120%)[\(] F (n) , F (n + 1) , F (n + 2) , dots.h #scale(x: 120%, y: 120%)[\)] . #h(2em) (247.4) $

A finite enclosure that predicts this sequence must distinguish any two starts with different continuations. Conversely, if only finitely many continuations occur, they themselves serve as states. Read the first entry and advance by deleting that entry.

#strong[Theorem 247.1.] Suppose \(247.3) holds and $F (b) eq.not 0$ for at least one $b > 1$. The following statements are equivalent.

+ There are finitely many distinct continuations $P_n$.
+ One finite cycle determines $F (n)$ for every positive $n$.
+ $F$ is a Dirichlet character of some positive modulus.
+ One finite set of the prime comparisons in Addendum 246 determines every $F (n)$.

When these conditions hold, let $M$ be the least positive period. Then

$ #box(stroke: 0.45pt + linecol, fill:soft, radius: 3pt, inset: (x: 12pt, y:6pt), [$ P_n = P_m quad arrow.l.r.double quad n equiv m med \( mod med M \) . $]) #h(2em) (247.5) $

The least enclosure that predicts the whole continuation has exactly $M$ distinguishable positions. Its size can exceed the number of different answers it reports.

=== Why the nonzero condition matters
<why-the-nonzero-condition-matters>
The reading $1 , 0 , 0 , 0 , dots.h$ satisfies \(247.3) and has two continuations. The first entry never returns. This is the only normalized case excluded by the condition on $b$. The equivalence of statements 2, 3 and 4 holds even without that condition.


#pagebreak()
#set text(size:12.05pt)
#text(font:sans,tracking:0.6pt,fill:aqua,size:10pt,weight:"bold")[§ 247.4]

== Multiplication makes a late return valid from the beginning
<multiplication-makes-a-late-return-valid-from-the-beginning>
#strong[Proof of Theorem 247.1.] If the continuations are finite in number, two starts $i < j$ share a continuation. Put $d = j - i$. Then

$ F (n + d) = F (n) #h(2em) upright("for every ") n gt.eq i . $

This leaves a possible exception before $i$. Complete multiplicativity removes it.

Fix any positive $n$. Choose a power $a = b^k$ so large that $a n gt.eq i$. Its reading $F (a) = F (b)^k$ is nonzero. The counts $a n$ and $a (n + d)$ are separated by $a$ full returns of length $d$. Consequently,

$ F (a) F (n + d) = F (a (n + d)) = F (a n) = F (a) F (n) . $

Cancel $F (a)$. The return holds at $n$, however early that position was. A finite cycle also gives finitely many continuations, so statements 1 and 2 are equivalent.

=== The least cycle determines the exceptional primes
<the-least-cycle-determines-the-exceptional-primes>
Let $M$ be the least positive period. For any $n$ with $F (n) eq.not 0$, put $g = gcd (n , M)$. Advancing $k$ by $M \/ g$ advances $n k$ by $(n \/ g) M$. Therefore

$ F (n) F (k + M \/ g) = F (n) F (k) . $

Cancellation would make $M \/ g$ a period. Minimality forces $g = 1$.

Conversely, if $gcd (n , M) = 1$, there is a positive $u$ with $u n equiv 1 med \( mod med M \)$. Thus $F (u) F (n) = F (1) = 1$. We have proved

$ #box(stroke: 0.45pt + linecol, fill:soft, radius: 3pt, inset: (x: 12pt, y:6pt), [$ F (n) eq.not 0 quad arrow.l.r.double quad gcd (n , M) = 1 . $]) #h(2em) (247.6) $

The nonzero readings form a character on the invertible residues modulo $M$. All other residues give zero. This is the #link("https://dlmf.nist.gov/27.8")[definition of a Dirichlet character];. We include the constant character of modulus 1. Every such character is periodic. This proves the equivalence with statement 3.

If $P_n = P_m$ with $n < m$, the difference $m - n$ is a period from $n$ onward. Moving any earlier start forward by a multiple of $M$ shows that the difference works everywhere. Dividing any period by $M$ leaves a remainder that would itself be a smaller period if positive. Hence $M$ divides $m - n$. The converse follows by periodicity. This proves \(247.5).

If no reading ever vanishes, take $n = M$ in \(247.6). Then $M = 1$, so the only possible finite cycle gives the constant reading $+ 1$.

The periodic character result is classical. See #link("https://www.math.uchicago.edu/~may/VIGRE/VIGRE2008/REUPapers/Binder.pdf#page=6")[Binder, Theorem 3.5];. The remaining step identifies exactly which records of multiplicity realize the cycle.


#pagebreak()
#set text(size:12.25pt)
#text(font:sans,tracking:0.6pt,fill:aqua,size:10pt,weight:"bold")[§ 247.5]

== Which multiplicities suffice
<which-multiplicities-suffice>
#strong[Theorem 247.2.] Suppose a reading has least positive period $M$. For a finite collection of prime comparisons, let $L$ be the least common multiple of their cutoffs. The collection determines every reading exactly when

$ #box(stroke: 0.45pt + linecol, fill:soft, radius: 3pt, inset: (x: 12pt, y:6pt), [$ M divides L . $]) #h(2em) (247.7) $

A collection with $L = M$ always exists. Its records distinguish exactly the different continuations.

#strong[Proof.] Recall the comparison introduced in #link("https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-246-the-universality-of-enclosure-and-the-limits-of-mathematical-unification.md")[Addendum 246, Theorem 246.1];. For a prime $p$ and depth $d$, retain

$ A_(p , d) (n) = (binom(n, k) med mod med p)_(0 lt.eq k < p^d) . $

Its cutoff is $p^d$. In particular, the selection counts at $k = 1 , p , dots.h , p^(d - 1)$ supply the first $d$ base-$p$ digits of $n$. Two counts give identical records for the entire collection exactly when they agree modulo $L$. The empty collection has $L = 1$.

If the record determines the reading, then $F (n + L) = F (n)$ for all positive $n$. The least period $M$ divides $L$. Conversely, if $M$ divides $L$, equal records force equality modulo $M$ and hence the same reading.

Choose one cutoff for each full prime power in the factorization of $M$. Their least common multiple is $M$. Equation \(247.5) now identifies equality of these records with equality of complete continuations. This proves Theorem 247.2 and completes Theorem 247.1. $square.stroked.tiny$

=== The role of the enclosure
<the-role-of-the-enclosure>
For a cycle of length twelve, cutoffs four and three suffice. Cutoffs two and three return together after six positions. They necessarily miss a distinction in any reading whose least period is twelve. Increasing the depth at two resolves it.

The four-position example requires only the two binary digits supplied by the single and pair counts. The count of pairs is essential. Counting singles modulo two indefinitely would never distinguish six from eight.

#strong[The enclosure determines which multiplicities must remain distinguishable.] Once those distinctions are specified, the same record determines the reading now, after any number of added occurrences, and after multiplication by any positive integer. Both operations respect equality modulo $M$.


#pagebreak()
#set text(size:12.25pt)
#text(font:sans,tracking:0.6pt,fill:aqua,size:10pt,weight:"bold")[§ 247.6]

== Two answers can require infinitely many distinctions
<two-answers-can-require-infinitely-many-distinctions>
Extend the two-answer example of #link("https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-246-the-universality-of-enclosure-and-the-limits-of-mathematical-unification.md")[Addendum 246, §246.4] to every prime. At a prime boundary $p$, admit two joint realizations. A complete group of $p$ copies of A realizes B. A complete group of $p$ copies of B realizes A.

Every prime replacement reverses the reading. Two reversals restore it. For a complete group of size $n$, write $Omega (n)$ for the number of prime factors counted with repetition. The sign of the replacement is the Liouville function

$ lambda (n) = (- 1)^(Omega (n)) . $

For twelve, the groupings $2 times 2 times 3$ and $3 times 2 times 2$ both give three reversals. Every ordering and grouping agrees because $Omega (a b) = Omega (a) + Omega (b)$.

There is even a preserved reading under a compensating change, as in the comparison with the absolute shtuka in #link("https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-245-the-absolute-shtuka-and-the-arithmetic-of-recursive-replacement.md")[Addendum 245, §245.5];. Put $R (n , s) = s lambda (n)$ for an orientation $s = plus.minus 1$. For every prime $p$,

$ R (p n , - s) = R (n , s) . $

This example isolates the invariant. A shtuka carries additional arithmetic structure.

=== What the next occurrence reveals
<what-the-next-occurrence-reveals>
At two and three the sign is negative. Multiplying both counts by the same positive integer will always give equal signs. Adding one to each count gives three and four. The first sign stays negative and the second turns positive. The distinction emerges in one step.

#strong[Proposition 247.3.] The prime reversal rule has exactly two continuations under multiplication. Under addition every distinct positive starting count has a different continuation.

#strong[Proof.] All future products satisfy $lambda (n k) = lambda (n) lambda (k)$. The present sign predicts every one of those answers, and both signs occur.

Suppose instead that two distinct starts share their additive continuation. Their positive difference $d$ gives a period after the earlier start. Take a multiple $a$ of $d$ beyond that start. Then $a$ and $2 a$ are separated by a whole number of periods, so $lambda (2 a) = lambda (a)$. Yet doubling is a prime replacement and therefore reverses the sign. This is impossible. $square.stroked.tiny$

#strong[A two-answer enclosure is complete for every further multiplication and insufficient for counting forward by ones.] This is why complete freedom to regroup one product cannot by itself establish arithmetic reciprocity.


#pagebreak()
#set text(size:12.25pt)
#text(font:sans,tracking:0.6pt,fill:aqua,size:10pt,weight:"bold")[§ 247.7]

== Every finite sample can agree
<every-finite-sample-can-agree>
#strong[Theorem 247.4.] For every finite set of primes there is a quadratic Dirichlet character that agrees with the prime reversal rule at all sampled primes. No single Dirichlet character agrees at every prime, even after any fixed finite set of exceptions is removed.

A character of modulus 53 gives a small example. It assigns $+ 1$ to nonzero squares modulo 53 and $- 1$ to nonsquares. Multiples of 53 give zero.

#figure(
align(center)[#table(
  columns: (2.4fr,1fr,1fr,1fr,1fr),
  align: (col, row) => (left,center,center,center,center,).at(col),
  inset: (x: 7pt,y:5.5pt),
  [Prime $p$], [2], [3], [5], [7],
  [Prime reversal $lambda (p)$],
  [$- 1$],
  [$- 1$],
  [$- 1$],
  [$- 1$],
  [Quadratic character $chi_53 (p)$],
  [$- 1$],
  [$- 1$],
  [$- 1$],
  [$+ 1$],
)]
)

The agreement extends to every product and every power of 2, 3 and 5. Seven distinguishes the two rules because $22^2 = 9 (53) + 7$. Including seven in the original test would simply have required another character.

#strong[Proof of finite agreement.] At each sampled odd prime $p$, choose a nonzero residue that is not a square. Such a residue exists because $x$ and $- x$ have the same square. The Chinese remainder theorem supplies a positive $D$ with all these residues and $D equiv 5 med \( mod med 8 \)$.

Use the #link("https://people.mpim-bonn.mpg.de/zagier/files/tex/UtrechtLectures/UtBook.pdf#page=61")[Jacobi character] $chi_D (n) = (n / D)$. Since $D equiv 1 med \( mod med 4 \)$, quadratic reciprocity gives $chi_D (p) = (D / p) = - 1$ at each selected odd prime. The supplementary law at two gives $chi_D (2) = - 1$.

#strong[Proof of global failure.] Let $B$ be the product of the excluded primes, or 1 if there are none. For any proposed modulus $M$, there exists a #link("https://github.com/leanprover-community/mathlib4/blob/v4.19.0/Mathlib/NumberTheory/PrimesCongruentOne.lean")[prime congruent to one] modulo $B M$. This prime lies outside the exceptions. Every character modulo $M$ takes value $+ 1$ there. Prime reversal gives $- 1$. $square.stroked.tiny$

=== One bound changes the result
<one-bound-changes-the-result>
For any proposed upper bound $K$ on the modulus, choose a prime congruent to 1 modulo $B thin K !$. #strong[That one prime rules out every character of every modulus up to $K$.]

Take $K = 5$ with no excluded primes. Since $5 ! = 120$, the prime $241 = 1 + 2 (120)$ returns to the position of 1 for every modulus from 1 through 5. All those characters give $+ 1$ at 241. The prime reversal rule gives $- 1$.

More generally, fix a domain of tests. If every finite sample can be matched with one common bound on the modulus, a global match exists. There are only finitely many characters within the bound. If each failed somewhere, one failed test per character would give a finite sample defeating them all. The converse follows by using the global character on every sample.


#pagebreak()
#set text(size:12.05pt)
#text(font:sans,tracking:0.6pt,fill:aqua,size:10pt,weight:"bold")[§ 247.8]

== The correspondence with Langlands
<the-correspondence-with-langlands>
#link("https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-245-the-absolute-shtuka-and-the-arithmetic-of-recursive-replacement.md")[Addendum 245] began with the agreement between arithmetic and harmonic descriptions. We can now exhibit one enclosing count that determines both descriptions in finite-order rank one over the rationals.

Let $M$ be the least period in Theorem 247.1 and let $zeta_M$ be a primitive $M$th root of unity. The automorphisms of $bb(Q) (zeta_M)$ are indexed by invertible residues $a$ modulo $M$. They satisfy

$ sigma_a (zeta_M) = zeta_M^a , #h(2em) sigma_a sigma_b = sigma_(a b) . $

#strong[Corollary 247.5.] The same finite selection record that determines all additive continuations gives a character of the cyclotomic Galois group. Set $rho (sigma_a) = F (a)$. Equation \(247.5) makes the assignment independent of the representative. Equations \(247.3) and \(247.6) make it multiplicative and nonzero. At each prime $p$ outside the divisors of $M$, the classical arithmetic Frobenius formula gives

$ #box(stroke: 0.45pt + linecol, fill:soft, radius: 3pt, inset: (x: 12pt, y:6pt), [$ rho ("Frob"_p) = F (p) = chi (p) . $]) #h(2em) (247.8) $

The #link("https://math.mit.edu/classes/18.785/2015fa/LectureNotes20.pdf")[Kronecker–Weber theorem] places every finite abelian extension of the rationals inside a cyclotomic field. A continuous finite-order rank-one Galois character cuts out just such an extension. Its values can therefore be read through one cyclotomic group. This supplies the converse direction for genuine arithmetic inputs. The proof of finite recurrence alone would leave that step open.

=== The precise scope of the result
<the-precise-scope-of-the-result>
The #link("https://janschuetz.perso.math.cnrs.fr/skripte/lecture_notes_arithlang.pdf#page=88")[Langlands correspondence] starts with independently specified arithmetic and automorphic objects. Prime reversal is an admissible recursive rule under #link("https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4377-L4439")[R²D Axioms 3 and 4];. It fails the global arithmetic requirement before it can serve as a Galois input. The example establishes the limit of an argument from recursive compatibility alone. The higher-rank correspondence requires further mathematics.

#strong[R²D locates the common requirement.] For a normalized completely multiplicative reading, one fixed finite record of selection multiplicities suffices exactly when the reading is a Dirichlet character. In the first example, that record consists of the parities of just two counts from the muscle calculation. Those two distinctions specify the position in a cycle, the value of a harmonic and the action of every odd prime on $i$.

#block(width:100%,fill:soft,inset:10pt)[#set text(font:sans,size:9.7pt)
#strong[Formal verification.] The 147 named theorems accompanying this addendum include Lean 4 and Mathlib proofs of the counting results, the sine identity, the finite and global prime tests, and the character on the cyclotomic Galois group. The identification of the action $zeta_M arrow.r.bar zeta_M^p$ with arithmetic Frobenius and the Kronecker–Weber theorem enter as classical results. The proof guide identifies the exact statements and their dependencies.
]

