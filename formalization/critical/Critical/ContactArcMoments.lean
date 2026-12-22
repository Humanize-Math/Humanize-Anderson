import Critical.ContactSmooth
import Critical.ContactFirstArc

/-! A bound on the height of the crossing and the corresponding
moment hypotheses. The zero-mode lower bound is supplied separately
by the choice of the first hitting radius. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)

open Stay.Source.EndpointKernel

structure ArcMoments (y : Contact Ω δ) (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)
    (g K A : ℝ) where
  mean : y.MeanChecks Q b g K
  c : ℝ
  pos : 0 < c
  upper : c ≤ 1/4
  L : ℝ
  D : ℝ
  nonneg : 0 ≤ L
  large : 1 ≤ D
  dominates : L^2 ≤ D
  allowance : 4*(fourthCost D c*greenCost c+1) ≤ K
  price : 2*(4+L*greenCost c)*g^2 ≤ A
  covariance : (∫ z, ‖cov Q (y.density Q b upper) z‖ ∂endpointVolume.prod endpointVolume) ≤
    L*g^2*y.S^2
  connected : (∫ z, ‖truncated Q (y.density Q b upper) z‖
      ∂(endpointVolume.prod endpointVolume).prod (endpointVolume.prod endpointVolume)) ≤
      D*g^(63/16:ℝ)*y.S^6
  rows : Source.Envelope Q (y.density Q b (by norm_num : (0:ℝ) ≤ 1/4)) g K

variable {y Q b} {g K A : ℝ}

theorem ArcMoments.integrals (h : y.ArcMoments Q b g K A)
    (hs : A ≤ |(y.mean Q 0 0).re|) : y.Integrals Q b g K :=
  ⟨h.mean,⟨⟨h.c,h.pos,h.upper,h.L,h.D,h.nonneg,h.large,h.dominates,h.allowance,
    h.price.trans hs,h.covariance,h.connected,h.rows⟩⟩⟩

end Critical.Trajectory.FirstContact.Contact

namespace Critical.Seed.Mesh
open Set
variable {β N τ : ℝ} {a : Setup β} (r : Mesh a N τ)
    (F : ℕ → ℝ → ℝ) (A : ℝ)

def Below (j : ℕ) :=
  ∀ i < j, ∀ t ∈ r.arc i, |F i t| < A

def StepBound (j : ℕ) (D : ℝ) :=
  |F (j+1) (r.logPoint (j+1)) - F j (r.logPoint (j+1))| ≤ D

variable {r F A} {j : ℕ} {x D : ℝ}

theorem Earliest.height (h : r.Earliest F A j x)
    (hc : ContinuousOn (F j) (r.arc j)) (h₀ : |F 0 (r.logPoint 0)| < A)
    (hd : 0 ≤ D) (hs : ∀ i, j = i+1 → r.StepBound F i D) :
    |F j x| ≤ A + D := by
  by_cases he : A < |F j x|
  · obtain ⟨i,_,rfl,rfl,hu⟩ := h.jump hc h₀ he
    have hh := hs i rfl
    unfold StepBound at hh
    have hz := (abs_add_le (F (i+1) (r.logPoint (i+1)) - F i (r.logPoint (i+1)))
      (F i (r.logPoint (i+1)))).trans (add_le_add hh hu.le)
    rwa [sub_add_cancel,add_comm D] at hz
  exact (le_of_not_gt he).trans (le_add_of_nonneg_right hd)

end Critical.Seed.Mesh
