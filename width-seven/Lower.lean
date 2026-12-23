import Walk
import Finish
open Strip
set_option autoImplicit false

def bonus : Array Nat := #[0, 2, 1, 1, 0, 1, 1, 1, 0, 2, 1, 1, 0, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 2, 1, 2, 1, 2, 0, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 1, 0, 1, 1, 2, 2, 2, 2, 1, 0, 1, 1, 2, 2, 2, 0, 1, 1, 2, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 1, 2, 1, 1, 1, 0, 0, 0, 1, 1, 2, 1, 1, 0, 1, 1, 2, 1, 2, 1, 0, 0, 1, 1, 2, 1, 1, 0, 1, 1, 2, 2, 2, 1, 1, 0, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 1, 1, 1, 0, 0, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 0, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 1, 1, 2, 2, 2, 0, 1, 1, 1, 1, 2, 0, 1, 1, 2, 1, 2, 2, 2, 0, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 2, 2, 1, 0, 0, 0, 1, 1, 2, 1, 1, 0, 1, 1, 2, 2, 2, 1, 1, 0, 1, 1, 2, 2, 2, 0, 1, 1, 2, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 1, 0, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 0, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2]

def val (ph m l r : Nat) : Int :=
  (r/2 : Nat) - ((l/2 : Nat) : Int) +
  if l ≥ 8 then 0 else if r ≥ 8 then -1 else
  ((bonus[ph*256+m*64+l*8+r]?.getD 0 : Nat) : Int)

theorem large {ph m l y c : Nat} (h : 8 ≤ l ∨ 8 ≤ y/2+c) :
    val ph m l (y/2+c) ≤ (c : Int)-1 + val (flip7 ph) ((m+3)%4) (l/2+c) y := by
  unfold val
  repeat first | omega | split

def visit7 (start init lo hi : Nat) :
    Nat → Rows → Nat → Nat → Nat → Nat → Int → Check
| 0,_,_,_,_,_,_ => fun _ => none
| d+1,a,ph,m,l,r,s =>
  if lo ≤ a.length ∧ m = 0 ∧ r = 0 ∧ s < 0 then fun _ => none else
  if hi ≠ 0 ∧ hi ≤ a.length then some else
  every (List.range (r+1)) fun c =>
    every [2*(r-c),2*(r-c)+1] fun y =>
      let x := l/2+c
      let z := s+(c : Int)-1
      if 0 ≤ z+val (flip7 ph) ((m+3)%4) x y then some else
      every (cols c 0) fun b tape =>
        match tape with
        | [] => none
        | token::rest =>
          let u := token.toNat-256
          if u = 0 then visit7 start init lo hi d (a++[b]) (flip7 ph) ((m+3)%4) x y z rest
          else if failsAt start init y (u/64) (u%64) (a++[b]) then some rest else none

def run7 (ph m l r lo hi : Nat) (k : Int) (data : String) :=
  (visit7 ph l lo hi 22 [] ph m l r (-k) data.toList).isSome
def base7 (ph m l r : Nat) := run7 ph m l r 0 0 (val ph m l r)
def end7 (ph lo hi k r : Nat) (data : String) :=
  decide ((k : Int) ≤ val ph (lo%4) 0 r) || run7 ph (lo%4) 0 r lo hi k data

