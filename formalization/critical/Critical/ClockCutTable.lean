import Critical.ClockCutFlow
import Critical.ClockBoxTerm

/-! Exact multiplicities in the polarized packet, before reflection of the lattice. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000


namespace FourPoint
open Quadrature

def branchL (f g : Grid 4 → ℝ) (p u w y : Frequencies) :=
  f (splitL p u)*Triple.terms g ![(splitL p u,p.2),w,y]
def branchR (f g : Grid 4 → ℝ) (p u w y : Frequencies) :=
  f (splitR p u)*Triple.terms g ![(p.1,splitR p u),w,y]

def branches (f g : Grid 4 → ℝ) (p u w y : Frequencies) :=
  branchL f g p u w y + branchL f g p w u y + branchL f g p y u w +
  branchR f g p u w y + branchR f g p w u y + branchR f g p y u w

def motion (f g : Grid 4 → ℝ) (p q w y : Frequencies) :=
  branches f g p q w y + branches f g q p w y +
    branches f g w q p y + branches f g y q w p

def polarized (f g : Grid 4 → ℝ) (k l : Grid 4) :=
  motion f g (0,l) (l,0) (k,0) (0,k) + 2*motion f g (k,l) (l,0) (0,k) (0,0)

def slope (Y L P R S y l p r s : ℝ) :=
  y*(20*Y+20*L+20*P+4*R+8*S) +
  l*(20*Y+20*P+24*L+16*R+28*S) +
  p*(20*Y+20*L+24*P+16*R+28*S) +
  r*(4*Y+12*R+16*L+16*P) + s*(8*Y+32*S+28*L+28*P)

variable {f g : Grid 4 → ℝ} (hf : ∀ i, f (-i) = f i) (hg : ∀ i, g (-i) = g i)
include hf hg

private theorem part0 (k l : Grid 4) :
    branches f g (0,l) (l,0) (k,0) (0,k) =
      f 0*(2*g 0+4*g k) +
      f l*(2*g 0+g (k+l)+g (k-l)+2*g k) +
      f k*(2*g 0+3*g (k+l)+2*g k+3*g (k-l)+2*g l) +
      f (k-l)*(2*g l+2*g k+2*g (k-l)) +
      f (k+l)*(2*g l+2*g k+2*g (k+l)) := by
  have e0 : 0+l-0 = l := by abel
  have e1 : l+k-0 = (k+l) := by abel
  have e2 : l+0-k = (-(k-l)) := by abel
  have e3 : k+l-l = k := by abel
  have e4 : k+0-k = 0 := by abel
  have e5 : 0+l-l = 0 := by abel
  have e6 : 0+k-0 = k := by abel
  have e7 : k+l-0 = (k+l) := by abel
  have e8 : l+k-l = k := by abel
  have e9 : 0+k-l = (k-l) := by abel
  have e10 : 0+0-k = (-k) := by abel
  have e11 : (-k)+l-0 = (-(k-l)) := by abel
  have e12 : (-k)+k-0 = 0 := by abel
  have e13 : l+(-k)-l = (-k) := by abel
  have e14 : k+(-k)-l = (-l) := by abel
  have e15 : l+0-l = 0 := by abel
  have e16 : k+0-0 = k := by abel
  have e17 : 0+0-0 = (0 : Grid 4) := by abel
  have e18 : l+0-(-(k-l)) = k := by abel
  have e19 : 0+0-(-(k-l)) = (k-l) := by abel
  have e20 : l+0-(k+l) = (-k) := by abel
  have e21 : k+0-(k+l) = (-l) := by abel
  simp only [branches,branchL,branchR,Triple.terms,Triple.momentum,splitL,splitR,
    Matrix.cons_val_zero,Matrix.cons_val_one,
    show ∀ p u w : Frequencies, ![p,u,w] 2 = w from fun p u w => rfl,
    e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,hf,hg]
  ring

private theorem part1 (k l : Grid 4) :
    branches f g (l,0) (0,l) (k,0) (0,k) =
      f 0*(2*g 0+4*g k) +
      f (k+l)*(2*g k+2*g l+2*g (k+l)) +
      f (k-l)*(2*g k+2*g l+2*g (k-l)) +
      f l*(2*g 0+g (k+l)+g (k-l)+2*g k) +
      f k*(2*g 0+3*g (k-l)+3*g (k+l)+2*g k+2*g l) := by
  have e0 : l+0-l = 0 := by abel
  have e1 : 0+k-0 = k := by abel
  have e2 : 0+0-k = (-k) := by abel
  have e3 : k+0-0 = k := by abel
  have e4 : k+0-k = 0 := by abel
  have e5 : 0+0-0 = (0 : Grid 4) := by abel
  have e6 : l+k-0 = (k+l) := by abel
  have e7 : (k+l)+0-l = k := by abel
  have e8 : (k+l)+0-k = l := by abel
  have e9 : 0+(k+l)-0 = (k+l) := by abel
  have e10 : 0+0-l = (-l) := by abel
  have e11 : l+0-k = (-(k-l)) := by abel
  have e12 : (-(k-l))+0-l = (-k) := by abel
  have e13 : (-(k-l))+k-0 = l := by abel
  have e14 : 0+(-(k-l))-0 = (-(k-l)) := by abel
  have e15 : k+(-(k-l))-0 = l := by abel
  have e16 : k+0-l = (k-l) := by abel
  have e17 : 0+l-0 = l := by abel
  have e18 : k+l-l = k := by abel
  have e19 : 0+l-l = 0 := by abel
  have e20 : 0+l-(-k) = (k+l) := by abel
  have e21 : 0+l-k = (-(k-l)) := by abel
  have e22 : k+l-k = l := by abel
  simp only [branches,branchL,branchR,Triple.terms,Triple.momentum,splitL,splitR,
    Matrix.cons_val_zero,Matrix.cons_val_one,
    show ∀ p u w : Frequencies, ![p,u,w] 2 = w from fun p u w => rfl,
    e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,hf,hg]
  ring

private theorem part2 (k l : Grid 4) :
    branches f g (k,0) (l,0) (0,l) (0,k) =
      f 0*(2*g 0+4*g l) +
      f (k+l)*(2*g k+2*g l+2*g (k+l)) +
      f (k-l)*(2*g k+2*g l+2*g (k-l)) +
      f l*(2*g 0+3*g (k-l)+3*g (k+l)+2*g k+2*g l) +
      f k*(2*g 0+g (k+l)+g (k-l)+2*g l) := by
  have e0 : k+l-0 = (k+l) := by abel
  have e1 : (k+l)+0-l = k := by abel
  have e2 : (k+l)+0-k = l := by abel
  have e3 : 0+(k+l)-0 = (k+l) := by abel
  have e4 : 0+0-k = (-k) := by abel
  have e5 : 0+0-l = (-l) := by abel
  have e6 : k+0-l = (k-l) := by abel
  have e7 : (k-l)+l-0 = k := by abel
  have e8 : (k-l)+0-k = (-l) := by abel
  have e9 : l+(k-l)-0 = k := by abel
  have e10 : l+0-k = (-(k-l)) := by abel
  have e11 : 0+(k-l)-0 = (k-l) := by abel
  have e12 : 0+l-0 = l := by abel
  have e13 : k+0-k = 0 := by abel
  have e14 : l+0-0 = l := by abel
  have e15 : l+0-l = 0 := by abel
  have e16 : 0+0-0 = (0 : Grid 4) := by abel
  have e17 : 0+k-(-l) = (k+l) := by abel
  have e18 : l+k-l = k := by abel
  have e19 : 0+k-l = (k-l) := by abel
  have e20 : 0+k-0 = k := by abel
  have e21 : l+k-k = l := by abel
  have e22 : 0+k-k = 0 := by abel
  simp only [branches,branchL,branchR,Triple.terms,Triple.momentum,splitL,splitR,
    Matrix.cons_val_zero,Matrix.cons_val_one,
    show ∀ p u w : Frequencies, ![p,u,w] 2 = w from fun p u w => rfl,
    e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,hf,hg]
  ring

private theorem part3 (k l : Grid 4) :
    branches f g (0,k) (l,0) (k,0) (0,l) =
      f 0*(2*g 0+4*g l) +
      f l*(2*g 0+3*g (k+l)+2*g l+3*g (k-l)+2*g k) +
      f k*(2*g 0+g (k+l)+g (k-l)+2*g l) +
      f (k-l)*(2*g k+2*g l+2*g (k-l)) +
      f (k+l)*(2*g l+2*g k+2*g (k+l)) := by
  have e0 : 0+l-0 = l := by abel
  have e1 : l+k-0 = (k+l) := by abel
  have e2 : l+0-l = 0 := by abel
  have e3 : k+l-k = l := by abel
  have e4 : k+0-l = (k-l) := by abel
  have e5 : 0+l-k = (-(k-l)) := by abel
  have e6 : 0+k-0 = k := by abel
  have e7 : k+l-0 = (k+l) := by abel
  have e8 : l+k-k = l := by abel
  have e9 : 0+k-k = 0 := by abel
  have e10 : 0+0-l = (-l) := by abel
  have e11 : (-l)+l-0 = 0 := by abel
  have e12 : (-l)+k-0 = (k-l) := by abel
  have e13 : l+(-l)-k = (-k) := by abel
  have e14 : k+(-l)-k = (-l) := by abel
  have e15 : k+0-(k-l) = l := by abel
  have e16 : 0+0-(k-l) = (-(k-l)) := by abel
  have e17 : k+0-k = 0 := by abel
  have e18 : l+0-0 = l := by abel
  have e19 : 0+0-0 = (0 : Grid 4) := by abel
  have e20 : l+0-(k+l) = (-k) := by abel
  have e21 : k+0-(k+l) = (-l) := by abel
  simp only [branches,branchL,branchR,Triple.terms,Triple.momentum,splitL,splitR,
    Matrix.cons_val_zero,Matrix.cons_val_one,
    show ∀ p u w : Frequencies, ![p,u,w] 2 = w from fun p u w => rfl,
    e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,hf,hg]
  ring

omit hf in
private theorem part4 {f : Grid 4 → ℝ} (k l : Grid 4) :
    branches f g (k,l) (l,0) (0,k) (0,0) =
      f 0*(4*g 0+4*g l+4*g k) +
      f (k+l)*(2*g 0+4*g l+2*g (k+l)+4*g k) +
      f k*(g 0+g (k+l)+g k+2*g (k-l)+g l) +
      f l*(g 0+g (k+l)+g k+2*g (k-l)+g l) := by
  have e0 : k+l-0 = (k+l) := by abel
  have e1 : (k+l)+0-k = l := by abel
  have e2 : (k+l)+0-0 = (k+l) := by abel
  have e3 : 0+(k+l)-l = k := by abel
  have e4 : 0+0-0 = (0 : Grid 4) := by abel
  have e5 : 0+0-k = (-k) := by abel
  have e6 : k+0-k = 0 := by abel
  have e7 : 0+l-0 = l := by abel
  have e8 : l+0-l = 0 := by abel
  have e9 : l+0-0 = l := by abel
  have e10 : 0+0-l = (-l) := by abel
  have e11 : k+0-0 = k := by abel
  have e12 : l+k-l = k := by abel
  have e13 : l+0-k = (-(k-l)) := by abel
  have e14 : 0+k-l = (k-l) := by abel
  have e15 : 0+k-0 = k := by abel
  have e16 : l+k-0 = (k+l) := by abel
  have e17 : l+k-(k+l) = 0 := by abel
  have e18 : 0+k-(k+l) = (-l) := by abel
  simp only [branches,branchL,branchR,Triple.terms,Triple.momentum,splitL,splitR,
    Matrix.cons_val_zero,Matrix.cons_val_one,
    show ∀ p u w : Frequencies, ![p,u,w] 2 = w from fun p u w => rfl,
    e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,hg]
  ring

private theorem part5 (k l : Grid 4) :
    branches f g (l,0) (k,l) (0,k) (0,0) =
      f 0*(g 0+g k+2*g (k-l)+g (k+l)+g l) +
      f k*(2*g 0+6*g k+2*g l+2*g (k-l)) +
      f (k-l)*(2*g 0+4*g (k-l)+2*g l+4*g k) +
      f l*(g 0+g k+2*g (k-l)+g (k+l)+g l) := by
  have e0 : l+k-l = k := by abel
  have e1 : k+0-k = 0 := by abel
  have e2 : k+0-0 = k := by abel
  have e3 : 0+k-0 = k := by abel
  have e4 : 0+0-0 = (0 : Grid 4) := by abel
  have e5 : 0+0-k = (-k) := by abel
  have e6 : l+0-k = (-(k-l)) := by abel
  have e7 : (-(k-l))+k-l = 0 := by abel
  have e8 : (-(k-l))+0-0 = (-(k-l)) := by abel
  have e9 : k+(-(k-l))-0 = l := by abel
  have e10 : 0+(-(k-l))-0 = (-(k-l)) := by abel
  have e11 : 0+k-l = (k-l) := by abel
  have e12 : l+0-0 = l := by abel
  have e13 : k+l-0 = (k+l) := by abel
  have e14 : 0+l-0 = l := by abel
  have e15 : 0+l-k = (-(k-l)) := by abel
  have e16 : 0+l-(-(k-l)) = k := by abel
  have e17 : k+l-k = l := by abel
  simp only [branches,branchL,branchR,Triple.terms,Triple.momentum,splitL,splitR,
    Matrix.cons_val_zero,Matrix.cons_val_one,
    show ∀ p u w : Frequencies, ![p,u,w] 2 = w from fun p u w => rfl,
    e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,hf,hg]
  ring

omit hf in
private theorem part6 {f : Grid 4 → ℝ} (k l : Grid 4) :
    branches f g (0,k) (l,0) (k,l) (0,0) =
      f 0*(g 0+g l+2*g (k-l)+g k+g (k+l)) +
      f l*(2*g 0+2*g k+6*g l+2*g (k-l)) +
      f (k-l)*(2*g 0+2*g k+4*g (k-l)+4*g l) +
      f k*(g 0+g l+2*g (k-l)+g k+g (k+l)) := by
  have e0 : 0+l-0 = l := by abel
  have e1 : l+k-l = k := by abel
  have e2 : l+0-0 = l := by abel
  have e3 : k+l-k = l := by abel
  have e4 : k+0-0 = k := by abel
  have e5 : 0+l-k = (-(k-l)) := by abel
  have e6 : 0+k-l = (k-l) := by abel
  have e7 : (k-l)+l-0 = k := by abel
  have e8 : (k-l)+0-0 = (k-l) := by abel
  have e9 : l+(k-l)-k = 0 := by abel
  have e10 : 0+(k-l)-k = (-l) := by abel
  have e11 : 0+0-0 = (0 : Grid 4) := by abel
  have e12 : l+0-k = (-(k-l)) := by abel
  have e13 : k+0-k = 0 := by abel
  have e14 : k+l-0 = (k+l) := by abel
  have e15 : k+0-l = (k-l) := by abel
  have e16 : k+0-(k-l) = l := by abel
  have e17 : 0+0-(k-l) = (-(k-l)) := by abel
  have e18 : l+0-l = 0 := by abel
  have e19 : 0+0-l = (-l) := by abel
  simp only [branches,branchL,branchR,Triple.terms,Triple.momentum,splitL,splitR,
    Matrix.cons_val_zero,Matrix.cons_val_one,
    show ∀ p u w : Frequencies, ![p,u,w] 2 = w from fun p u w => rfl,
    e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,hg]
  ring

private theorem part7 (k l : Grid 4) :
    branches f g (0,0) (l,0) (0,k) (k,l) =
      f l*(2*g 0+4*g (k-l)+2*g k+2*g l+2*g (k+l)) +
      f k*(2*g 0+4*g (k-l)+2*g l+2*g k+2*g (k+l)) +
      f (k-l)*(4*g k+4*g l+4*g (k-l)) := by
  have e0 : 0+l-0 = l := by abel
  have e1 : l+0-k = (-(k-l)) := by abel
  have e2 : l+k-l = k := by abel
  have e3 : 0+k-l = (k-l) := by abel
  have e4 : k+l-0 = (k+l) := by abel
  have e5 : k+0-k = 0 := by abel
  have e6 : 0+0-k = (-k) := by abel
  have e7 : (-k)+l-0 = (-(k-l)) := by abel
  have e8 : (-k)+k-l = (-l) := by abel
  have e9 : l+(-k)-0 = (-(k-l)) := by abel
  have e10 : k+(-k)-0 = 0 := by abel
  have e11 : (k-l)+l-0 = k := by abel
  have e12 : (k-l)+0-k = (-l) := by abel
  have e13 : l+(k-l)-0 = k := by abel
  have e14 : 0+(k-l)-0 = (k-l) := by abel
  have e15 : 0+0-l = (-l) := by abel
  have e16 : 0+0-(-l) = l := by abel
  have e17 : k+0-(-l) = (k+l) := by abel
  have e18 : 0+k-0 = k := by abel
  have e19 : 0+l-k = (-(k-l)) := by abel
  have e20 : l+0-(-(k-l)) = k := by abel
  have e21 : 0+0-(-(k-l)) = (k-l) := by abel
  simp only [branches,branchL,branchR,Triple.terms,Triple.momentum,splitL,splitR,
    Matrix.cons_val_zero,Matrix.cons_val_one,
    show ∀ p u w : Frequencies, ![p,u,w] 2 = w from fun p u w => rfl,
    e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,hf,hg]
  ring

theorem polarized_eq (k l : Grid 4) :
    polarized f g k l = slope (g 0) (g l) (g k) (g (k+l)) (g (k-l))
      (f 0) (f l) (f k) (f (k+l)) (f (k-l)) := by
  rw [polarized,motion,motion,
    part0 hf hg k l,
    part1 hf hg k l,
    part2 hf hg k l,
    part3 hf hg k l,
    part4 (f:=f) hg k l,
    part5 hf hg k l,
    part6 (f:=f) hg k l,
    part7 hf hg k l]
  unfold slope
  ring

end FourPoint
end Critical.TwoLoop.Physical.Character

