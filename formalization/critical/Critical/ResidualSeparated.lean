import Critical.ResidualCov
import Critical.AlarmMassPacking

/-! A decoupling radius chosen separately for every pair of
matrix entries. Short entries use the local replacement, long
entries are estimated directly by off-diagonal decay. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsSepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsSepTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}


def span (x y z u : UnitTorus) := max (max (dist x y) (dist z u)) (dist x z)

structure Separated (P : ProbabilityMeasure Ω) (p : Seed.Cover w)
    (X : Fin p.n → Fin p.n → Ω → ℂ) (M E D κ : ℝ) : Prop where
  lower : 0 < w
  upper : w ≤ 1
  cost : 0 ≤ M
  ext : 0 ≤ E
  decay : 0 < κ
  distance : 0 < D
  moment : ∀ i j, RMS P (X i j) (w^2*M)
  far : ∀ i j R, D*w ≤ R → R ≤ dist (p.center i) (p.center j) →
    RMS P (X i j) (w^2*E*Real.exp (-(κ*(R/w))))
  localize : ∀ i j k l R, D*w ≤ R → dist (p.center i) (p.center j) ≤ R →
    dist (p.center k) (p.center l) ≤ R → 32*R ≤ dist (p.center i) (p.center k) →
    ∃ U V : Ω → ℂ, IndepFun U V (P : Measure Ω) ∧
      RMS P (fun z => X i j z-U z) (w^2*E*Real.exp (-(κ*(R/w)))) ∧
      RMS P (fun z => X k l z-V z) (w^2*E*Real.exp (-(κ*(R/w))))

variable {Z₀ : Fin p₀.n → Fin p₀.n → Ω → ℂ}

theorem Separated.large (h : Separated P p₀ Z₀ M₀ E D κ) (i j k l : Fin p₀.n)
    (hr : 32*D*w ≤ span (p₀.center i) (p₀.center j) (p₀.center k) (p₀.center l)) :
    let s := span (p₀.center i) (p₀.center j) (p₀.center k) (p₀.center l)
    ‖covar P (Z₀ i j) (Z₀ k l)‖ ≤ w^4*(12*M₀*E)*Real.exp (-κ/32*(s/w)) := by
  intro s
  let R := s/32
  have hw := h.lower
  have hm := h.cost
  have he := h.ext
  have ha : D*w ≤ R := by unfold R s; linarith only [hr]
  have hb : 0 ≤ w^2*M₀*(w^2*E*Real.exp (-(κ*(R/w)))) := by positivity
  have hu : w^4*(12*M₀*E)*Real.exp (-κ/32*(s/w)) =
      12*(w^2*M₀)*(w^2*E*Real.exp (-(κ*(R/w)))) := by
    rw [show -κ/32*(s/w) = -(κ*(R/w)) by unfold R;ring]
    ring
  rw [hu]
  by_cases hi : R ≤ dist (p₀.center i) (p₀.center j)
  · refine ((h.far i j R ha hi).cov (h.moment k l)).trans ?_
    linarith only [hb]
  by_cases hk : R ≤ dist (p₀.center k) (p₀.center l)
  · refine ((h.moment i j).cov (h.far k l R ha hk)).trans ?_
    linarith only [hb]
  have hs : R ≤ s := by unfold R; linarith only [(mul_pos h.distance hw).trans_le ha,
    show R=s/32 from rfl]
  have hd : 32*R ≤ dist (p₀.center i) (p₀.center k) := by
    rw [show 32*R=s by unfold R;ring]
    have hx : max (dist (p₀.center i) (p₀.center j)) (dist (p₀.center k) (p₀.center l)) < s :=
      (max_lt (not_le.mp hi) (not_le.mp hk)).trans_le hs
    exact (le_max_iff.mp (show s ≤ max (max (dist (p₀.center i) (p₀.center j))
      (dist (p₀.center k) (p₀.center l))) (dist (p₀.center i) (p₀.center k)) from le_rfl)).resolve_left
      (not_le.mpr hx)
  obtain ⟨_,_,hi',hx,hy⟩ := h.localize i j k l R ha (not_le.mp hi).le (not_le.mp hk).le hd
  exact approximate (h.moment i j) (h.moment k l) hx hy hi'

end Residual

end Critical.Trajectory.FirstContact.Outer
