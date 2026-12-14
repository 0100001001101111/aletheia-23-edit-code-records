import Conjectures.OrbitMeta

namespace Pilot2BReps

def repsE3_8_4_b0 : List (List AletheiaSpec.Sym) := [
  [.s0, .s0, .s0, .s0, .s0, .s0, .s0, .s0],
  [.s0, .s0, .s0, .s1, .s1, .s2, .s2, .s2],
  [.s0, .s0, .s1, .s0, .s1, .s0, .s1, .s1],
  [.s0, .s1, .s0, .s0, .s1, .s1, .s0, .s1],
  [.s0, .s1, .s0, .s1, .s2, .s2, .s1, .s0]
]

def repsE3_8_4_b1 : List (List AletheiaSpec.Sym) := [
  [.s0, .s1, .s1, .s1, .s1, .s0, .s0, .s2],
  [.s0, .s1, .s1, .s2, .s0, .s1, .s1, .s2]
]

def repsE3_8_4 : List (List AletheiaSpec.Sym) :=
  (repsE3_8_4_b0 ++ repsE3_8_4_b1)

def repsE3_9_4_b0 : List (List AletheiaSpec.Sym) := [
  [.s0, .s0, .s0, .s0, .s0, .s0, .s0, .s0, .s0],
  [.s0, .s0, .s0, .s1, .s1, .s2, .s2, .s1, .s0],
  [.s0, .s0, .s0, .s1, .s2, .s0, .s0, .s2, .s1]
]

def repsE3_9_4_b1 : List (List AletheiaSpec.Sym) := [
  [.s0, .s0, .s1, .s0, .s0, .s1, .s1, .s1, .s0],
  [.s0, .s0, .s1, .s0, .s1, .s2, .s1, .s2, .s2],
  [.s0, .s0, .s1, .s2, .s0, .s2, .s0, .s0, .s2]
]

def repsE3_9_4_b2 : List (List AletheiaSpec.Sym) := [
  [.s0, .s0, .s1, .s2, .s2, .s2, .s2, .s2, .s1],
  [.s0, .s1, .s0, .s0, .s0, .s2, .s1, .s0, .s2],
  [.s0, .s1, .s0, .s2, .s2, .s0, .s2, .s0, .s1]
]

def repsE3_9_4_b3 : List (List AletheiaSpec.Sym) := [
  [.s0, .s1, .s1, .s2, .s0, .s1, .s2, .s2, .s0],
  [.s0, .s1, .s1, .s2, .s2, .s2, .s1, .s1, .s0]
]

def repsE3_9_4 : List (List AletheiaSpec.Sym) :=
  ((repsE3_9_4_b0 ++ repsE3_9_4_b1) ++ (repsE3_9_4_b2 ++ repsE3_9_4_b3))

def repsE3_10_4_b0 : List (List AletheiaSpec.Sym) := [
  [.s0, .s0, .s0, .s0, .s0, .s0, .s0, .s0, .s0, .s0],
  [.s0, .s0, .s0, .s0, .s0, .s1, .s1, .s1, .s1, .s1],
  [.s0, .s0, .s0, .s0, .s1, .s1, .s2, .s2, .s0, .s1],
  [.s0, .s0, .s0, .s0, .s1, .s2, .s0, .s2, .s1, .s0]
]

def repsE3_10_4_b1 : List (List AletheiaSpec.Sym) := [
  [.s0, .s0, .s0, .s1, .s1, .s0, .s0, .s1, .s0, .s2],
  [.s0, .s0, .s0, .s1, .s1, .s1, .s1, .s0, .s0, .s0],
  [.s0, .s0, .s0, .s1, .s2, .s2, .s0, .s1, .s1, .s1],
  [.s0, .s0, .s0, .s1, .s2, .s2, .s1, .s2, .s2, .s0]
]

def repsE3_10_4_b2 : List (List AletheiaSpec.Sym) := [
  [.s0, .s0, .s1, .s0, .s2, .s0, .s2, .s2, .s0, .s2],
  [.s0, .s0, .s1, .s1, .s0, .s2, .s1, .s1, .s2, .s2],
  [.s0, .s0, .s1, .s1, .s1, .s1, .s2, .s0, .s1, .s1],
  [.s0, .s0, .s1, .s1, .s1, .s2, .s2, .s2, .s0, .s0]
]

def repsE3_10_4_b3 : List (List AletheiaSpec.Sym) := [
  [.s0, .s0, .s1, .s1, .s2, .s0, .s1, .s0, .s1, .s0],
  [.s0, .s0, .s1, .s2, .s0, .s0, .s2, .s1, .s0, .s0],
  [.s0, .s0, .s1, .s2, .s2, .s0, .s0, .s1, .s2, .s2],
  [.s0, .s1, .s0, .s0, .s0, .s1, .s0, .s2, .s0, .s2]
]

def repsE3_10_4_b4 : List (List AletheiaSpec.Sym) := [
  [.s0, .s1, .s0, .s0, .s2, .s0, .s0, .s0, .s1, .s2],
  [.s0, .s1, .s0, .s1, .s1, .s2, .s0, .s2, .s2, .s1],
  [.s0, .s1, .s1, .s0, .s1, .s1, .s0, .s1, .s1, .s0]
]

def repsE3_10_4_b5 : List (List AletheiaSpec.Sym) := [
  [.s0, .s1, .s1, .s1, .s0, .s0, .s0, .s1, .s2, .s0],
  [.s0, .s1, .s1, .s1, .s0, .s1, .s0, .s0, .s0, .s1],
  [.s0, .s1, .s1, .s1, .s1, .s1, .s1, .s2, .s2, .s0],
  [.s0, .s1, .s1, .s2, .s0, .s2, .s0, .s1, .s1, .s2]
]

def repsE3_10_4_b6 : List (List AletheiaSpec.Sym) := [
  [.s0, .s1, .s2, .s0, .s2, .s2, .s1, .s2, .s0, .s1],
  [.s0, .s1, .s2, .s1, .s0, .s2, .s1, .s0, .s1, .s2],
  [.s0, .s1, .s2, .s2, .s1, .s1, .s0, .s0, .s1, .s2],
  [.s0, .s1, .s2, .s2, .s1, .s2, .s1, .s1, .s2, .s0]
]

def repsE3_10_4 : List (List AletheiaSpec.Sym) :=
  ((repsE3_10_4_b0 ++ (repsE3_10_4_b1 ++ repsE3_10_4_b2)) ++ ((repsE3_10_4_b3 ++ repsE3_10_4_b4) ++ (repsE3_10_4_b5 ++ repsE3_10_4_b6)))

def repsV3_8_4_b0 : List (List AletheiaSpec.Sym) := [
  [],
  [.s0, .s0, .s0, .s0],
  [.s0, .s0, .s0, .s0, .s0, .s0, .s0, .s0],
  [.s0, .s0, .s0, .s0, .s1, .s1, .s1, .s1],
  [.s0, .s0, .s1, .s1, .s1, .s0, .s1, .s2],
  [.s0, .s0, .s1, .s1, .s2, .s2, .s0, .s0]
]

def repsV3_8_4_b1 : List (List AletheiaSpec.Sym) := [
  [.s0, .s1, .s0, .s1, .s2, .s0, .s2, .s0],
  [.s0, .s1, .s1, .s0, .s1, .s0, .s0, .s1],
  [.s0, .s1, .s1, .s0, .s2, .s1, .s1, .s2],
  [.s0, .s1, .s2, .s0, .s0, .s2, .s1, .s0]
]

def repsV3_8_4 : List (List AletheiaSpec.Sym) :=
  (repsV3_8_4_b0 ++ repsV3_8_4_b1)

end Pilot2BReps
