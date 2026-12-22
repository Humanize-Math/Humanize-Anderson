import Critical.SpatialRetain

/-! The screened equation at an earlier time can retain every
subsequent change up to a second time threshold. The gap comes
from the actual smaller prefix and monotonicity of the insertions. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


variable {r : Mesh q.setup N τ}

def lastAt (r : Mesh q.setup N τ) (j : ℕ) (s : ℝ) :=
  Nat.findGreatest (fun i => r.t i ≤ s) j

theorem last_le (r : Mesh q.setup N τ) (j : ℕ) (s : ℝ) : lastAt r j s ≤ j :=
  Nat.findGreatest_le _

theorem at_last (hj : ℕ) (hs : τ ≤ s) : r.t (lastAt r hj s) ≤ s :=
  Nat.findGreatest_spec (P := fun i=> r.t i ≤ s) (Nat.zero_le hj) (r.start.le.trans hs)

theorem last_lt (h : lastAt r j s < i) (hi : i ≤ j) : s < r.t i :=
  lt_of_not_ge fun hh => (not_le_of_gt h) (Nat.le_findGreatest hi hh)

theorem last_mono (r : Mesh q.setup N τ) (j : ℕ) (hs : τ ≤ s) (ht : s ≤ t) :
    lastAt r j s ≤ lastAt r j t :=
  Nat.le_findGreatest (last_le _ _ _) ((at_last j hs).trans ht)

theorem close_last (hj : j ≤ r.k)
    (hu : s ≤ (1+10*q.setup.δ/2)*r.t j) :
    s ≤ (1+10*q.setup.δ/2)*r.t (lastAt r j s) := by
  rcases (last_le r j s).eq_or_lt with he|he
  · rw [he]; exact hu
  · exact (last_lt (Nat.lt_succ_self _) he).le.trans
      (r.drift _ (he.trans_le hj)).2

theorem gap_at (h : a.Origin W₀ φ L B) (hj : j ≤ a.r.k) (hs : a.τ ≤ s)
    (hu : s ≤ (1+10*q.setup.δ/2)*a.r.t j)
    (hl : lastAt a.r j s ≤ i) (hi : i ≤ j) (z : Space Ω) :
    Screen.Lower a.a (Screen.form ((a.pre i).A z)) s (10*q.setup.δ) := by
  obtain ⟨N,v,c,x,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := h
  let d := sample φ (Seed.copy W₀ 0) B v c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := (m.rule W₀ r a ⌊v.length⌋₊).flow r hn d
  let run := f.run d z hp (start.clipped hm _ _) start.good
    (m.geometry W₀ r hG hn d fit rfl (seed_commutes φ (Seed.copy W₀ 0) B v c _) z)
  have he : run.t (lastAt r j s) = r.t (lastAt r j s) := f.time d _
  have hb := run.evolution.at_radius ((last_le r j s).trans hj)
    (he.le.trans (at_last j hs)) (by rw [he]; exact close_last hj hu)
  intro u
  exact (hb u).trans (add_le_add (run.evolution.increase hl (hi.trans hj) u) le_rfl)

structure Frozen (a : Course (Space Ω) m) (i : ℕ) (w : ℝ)
    (y : Contact (Space Ω) β) : Prop where
  phase : y.b = a.pre i
  symbol : y.a = a.a
  time : y.S = w^2
  ready : ∀ z, Prepared (y.b.V z) w Method.heatCost

theorem retain (h : a.Origin W₀ φ L B) (hd : β ≤ 10*q.setup.δ) (hj : j ≤ a.r.k)
    (hw : 0 < w) (hs : a.τ ≤ w^2) (hu : w^2 ≤ (1+10*q.setup.δ/2)*a.r.t j)
    (hl : w^2 ≤ s) (he : s ≤ w^2*(⌊a.i.length⌋₊:ℝ)^2) :
    ∃ y : Contact (Space Ω) β, Frozen a (lastAt a.r j s) w y := by
  let i := lastAt a.r j s
  have hi : i ≤ j := last_le _ _ _
  have hx : (a.pre i).ref.D = a.a.D := by
    obtain ⟨G,hG,h₁,h₂⟩ := h.represent i
    rw [h₁,h₂,matrixKinetic_eq_heat]
  have ht : time (-Real.log w) = w^2 := by rw [time,neg_neg,Real.exp_log hw]
  refine ⟨{ s := -Real.log w, b := a.pre i, a := a.a, principal := hx, pos := q.setup.beta, gap := ?_ },rfl,rfl,ht,?_⟩
  · intro z u
    have hh := gap_at h hj hs hu (last_mono a.r j hs hl) hi z u
    have hv : Screen.corr a.a (w^2) = a.a.L (-Real.log w) := Screen.corr_radius a.a hw
    rw [Screen.level,hv,Screen.form,Screen.mass] at hh
    rw [ht,screened_apply,inner_add_left,Complex.add_re]
    refine (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans ?_
    rw [← div_le_iff₀' (sq_pos_of_pos hw),mul_div_right_comm]
    exact hh
  · intro z ψ k g h₁
    have hn : 0 < (⌊a.i.length⌋₊:ℝ) := by
      obtain ⟨_,_,_,_,_,_,hn,_,_,_,_,_,_,rfl⟩ := h
      exact hn
    exact prepared h z (hi.trans hj) hw ((div_le_iff₀ (sq_pos_of_pos hn)).mpr
      ((at_last j (hs.trans hl)).trans he)) g h₁

end Critical.Shield.Spatial
