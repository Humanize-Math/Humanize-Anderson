import Critical.TangentFourthSteady
import Critical.TangentFourthSparse

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

open Start (Major)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {E : Set Ω} {n p : ℕ} {X Y : Ω → Op}
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1

variable {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

theorem bracketList_smul (ds : List I) (q : ℂ) (M : Op) :
    bracketList ds (q • M) = q • bracketList ds M := by
  induction ds generalizing M with
  | nil => rfl
  | cons d ds ih => rw [bracketList,bracket_scale,ih,bracketList]

theorem Rows.unscale {t : ℝ} (ht : 0 < t)
    (h : Rows P E p n w A (fun z => (t:ℂ) • X z)) :
    Rows P E p n w (A/t) X := by
  refine ⟨div_nonneg h.pos ht.le,?_⟩
  intro ds hd k
  refine ((h.bound ds hd k).scale (inv_nonneg.mpr ht.le)).mono (le_of_eq ?_)
    (.of_forall fun z => ?_)
  · unfold price
    ring
  · rw [bracketList_smul,ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg ht.le,inv_mul_cancel_left₀ ht.ne']

theorem Rows.unit (hp : 0 < p) (hw : 0 ≤ w) :
    Rows P E p n w 1 (fun _ => 1) := by
  refine Rows.commuting hp hw zero_le_one (fun _ _ => bracket_one _) (fun k => ?_)
  refine (Major.fixed hp zero_le_one).mono le_rfl (.of_forall fun z => ?_)
  rw [ContinuousLinearMap.one_apply,(torusOperatorMode_orthonormal 1).norm_eq_one]

theorem Rows.insertion {l : ℕ} {Y : ℕ → Ω → Op} {U T : Ω → Op} {t : ℝ}
    (ht : 0 < t) (hw : 0 ≤ w) (g : Waves W 4 w B X)
    (hu : Scattered P 4 w A U)
    (hs : ∀ i < l, Scattered P 4 w C (Y i))
    (h : ∀ z, (t:ℂ) • T z = U z - ∑ i ∈ Finset.range l, Y i z) :
    Rows P E 2 4 w ((A + 16*(2*A)*B + l*(C+16*(2*C)*B))/t)
      (fun z => T z * (1+X z)) := by
  have ha := hu.trial (E := E) hw g
  have hb := Rows.sum_range (E := E) (by decide : 0 < 2) (fun i hi => (hs i hi).trial hw g)
  apply Rows.unscale ht
  simp only [← smul_mul_assoc,h,sub_mul,Finset.sum_mul]
  exact ha.sub hb (by decide)

theorem Rows.defect {U T : Ω → Op} {d : ℝ} (hw : 0 ≤ w)
    (g : Rows P E 2 4 w B X)
    (hu : Rows P E 2 4 w A (fun z => (U z-Y z+T z)*(1+X z)))
    (hs : Steady P E 4 w d T)
    (hr : Rows P E 2 4 w C (fun z => Y z*X z)) :
    Rows P E 2 4 w (A+16*d*(1+B)+C) (fun z => U z*(1+X z)-Y z) := by
  have hd := hs.mul (by decide) hw ((Rows.unit (by decide) hw).add g (by decide))
  have he : (fun z => U z*(1+X z)-Y z) =
      fun z => ((U z-Y z+T z)*(1+X z)-T z*(1+X z))+Y z*X z := by
    funext z
    rw [add_mul,sub_mul,add_sub_cancel_right,mul_add (Y z),mul_one]
    abel
  rw [he]
  simpa only [show (2:ℝ)^4 = 16 by norm_num] using (hu.sub hd (by decide)).add hr (by decide)


end Critical.Trajectory.FirstContact.Outer.Block

