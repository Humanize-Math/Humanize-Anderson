import Critical.ClockWickParts

/-! The tested contribution of each of the four contractions to the two stable seminorms. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)

variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}

open Return.Difference

variable {t : ℝ}


namespace Character
open Quadrature Shield.Method


open Shield.Alarm.Mass.Force
variable [IsProbabilityMeasure μ]


abbrev PairArray := Grid 4 → Grid 4 → ℝ

def pointPair (G : KineticMatrix) (t : ℝ) (k : Grid 4) : PairArray →ₗ[ℝ] ℝ where
  toFun F := Stable.seminorm G k t (F 0 k)/(1+axisValue G k)
  map_add' F H := by simp only [Pi.add_apply,Stable.seminorm]; ring
  map_smul' c F := by simp only [Pi.smul_apply,Stable.seminorm,smul_eq_mul,RingHom.id_apply]; ring

def pointAxis (G : KineticMatrix) (t : ℝ) (m k : Grid 4) : PairArray →ₗ[ℝ] ℝ where
  toFun F := Stable.seminorm G k t ((F m k + F (-m) k)/2-F 0 k)
  map_add' F H := by simp only [Pi.add_apply,Stable.seminorm]; ring
  map_smul' c F := by simp only [Pi.smul_apply,Stable.seminorm,smul_eq_mul,RingHom.id_apply]; ring

def PairSize (G : KineticMatrix) (t : ℝ) (F : PairArray) (A : ℝ) : Prop :=
  ∀ k, |pointPair G t k F| ≤ A ∧ ∀ i j, |pointAxis G t (direction i j) k F| ≤ A

def ThirdSize (G : KineticMatrix) (t : ℝ) (F : Grid 4 → ℝ) (A : ℝ) : Prop :=
  ∀ k, |gauss G (radiusTime t) (1/2) k*F k| ≤ A

structure Contributions (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t A H : ℝ) : Prop where
  three : PairSize G t (triangleError r G j t) A
  one : PairSize G t (meanError r G j t) A
  normalization : PairSize G t (transportError r j t) A
  moving : PairSize G t (pairMotion r G j t) A
  two : ThirdSize G t (binaryError r G j t) H
  four : ThirdSize G t (boxError r G j t) H
  linear : ThirdSize G t (linearError r G j t) H
  changing : ThirdSize G t (cubicMotion r G j t) H

variable {A H : ℝ}

theorem four_costs {a b c d : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A) (hc : |c| ≤ A)
    (hd : |d| ≤ A) : |a+b+c-d| ≤ 4*A := by
  refine (abs_sub _ _).trans (add_le_add ?_ hd |>.trans_eq (show 3*A+A = 4*A by ring))
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc).trans_eq
    (by ring))

theorem pair_costs {a b c d : PairArray} (ha : PairSize G t a A)
    (hb : PairSize G t b A) (hc : PairSize G t c A) (hd : PairSize G t d A) :
    PairSize G t (a+b+c-d) (4*A) := by
  intro k
  constructor
  · rw [map_sub,map_add,map_add]
    exact four_costs (ha k).1 (hb k).1 (hc k).1 (hd k).1
  · intro i j
    rw [map_sub,map_add,map_add]
    exact four_costs ((ha k).2 i j) ((hb k).2 i j) ((hc k).2 i j) ((hd k).2 i j)

theorem Contributions.bound (hr : Force.Mean.Preserves (r.field j t))
    (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
    (hs : Stationary μ (r.field j t) t)
    (h : Valid r j) (ht : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)))
    (hp : 0 < r.profile j t) (q : Contributions r G j t A H) (k : Grid 4) :
    |Stable.pairCost r G k j t| ≤ 4*A ∧
    (∀ i l, |Stable.axisCost r G (direction i l) k j t| ≤ 4*A) ∧
    |Stable.thirdCost r G k j t| ≤ 4*H := by
  have he : pairSource r j G t = triangleError r G j t + meanError r G j t +
      transportError r j t - pairMotion r G j t :=
    funext fun _ => funext fun _ => pair_split hi hs h ht hp G _ _
  have hh := pair_costs q.three q.one q.normalization q.moving k
  rw [← he] at hh
  refine ⟨hh.1,hh.2,?_⟩
  rw [Stable.thirdCost,third_split hi hs h ht hp hr,mul_sub,mul_add,mul_add]
  exact four_costs (q.two k) (q.four k) (q.linear k) (q.changing k)

end Character
end Critical.TwoLoop.Physical
