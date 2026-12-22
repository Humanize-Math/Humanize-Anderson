import Critical.OriginLift
import Critical.OriginSaving
import Critical.OriginUniform

/-! Finely truncated cubic observations with the discarded square
included. The sixth-order correction consumes at most half the
available variance error budget. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open PAM4D FixedMass Modes TwoLoop TwoLoop.Return
variable {φ : UnitTorusMollifier} {Q G : KineticMatrix} {ε c : ℝ}


open Trajectory.FirstContact.Outer MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {i j : Cutoff} {h : ℝ}

def fullVariance (φ : UnitTorusMollifier) (Q : KineticMatrix) (ε ℓ c g a w h : ℝ)
    (i : Cutoff) :=
  let τ := (ε*ℓ)^2
  let q := g^2+h*w
  varianceActual φ W i Q τ (Real.sqrt q) q (c+h*a/τ)

def tail (φ : UnitTorusMollifier) (Q : KineticMatrix) (ε ℓ c g a w h : ℝ)
    (i : Cutoff) (s : Finset (Fin 4 → ℤ)) :=
  fullVariance W φ Q ε ℓ c g a w h i s - changedVariance W φ Q ε ℓ c g a w h i s

theorem tail_eq (s : Finset (Fin 4 → ℤ)) :
    let τ := (ε*ℓ)^2
    tail W φ Q ε ℓ c g a w h i s =
      Step.sixth (g^2+h*w) (-2*greenAt Q τ 0*(c+h*a/τ-1))
        (Wick.thirdSquare φ W i Q τ s) (crossSum φ W i Q τ s) := by
  intro τ
  simp only [tail,fullVariance,changedVariance,corrected,sub_sub_cancel]
  exact Wick.tail_identity W s _ _

theorem tail_control {u : (Fin 4 → ℤ) → ℝ}
    (p : Wick.Envelope φ i j h M u) (hh : h ≠ 0) (hh' : |h| ≤ 1) (hl : 0 < L)
    (hM : 15*(2+M)*M^2 ≤ t) (hu : (∑' k,u k) ≤ L^4*M)
    (hQ : matrixCube Q (1/8)) (hs : Small t g ℓ) (hC : C+2 ≤ t)
    (hc : |(L⁻¹*ℓ)^2*(c-1)| ≤ t^5*g^2)
    (ha : |a| ≤ 2*C*(g*ℓ^2)^2) (hw : |w| ≤ g^2)
    (s : Finset (Fin 4 → ℤ)) :
    Step h (tail W φ Q L⁻¹ ℓ c g a w h i s) (tail W φ Q L⁻¹ ℓ c g a w 0 j s)
      (t^2*(g*ℓ^2)^5/2) := by
  have he := zero_lt_one.trans_le hs.lower
  have ht : 0 < (L⁻¹*ℓ)^2 := by positivity
  have hk : |greenAt Q ((L⁻¹*ℓ)^2) 0| ≤ (L⁻¹*ℓ)^2 := by
    have hh₀ : 0 < matrixSymbol Q 0 := (matrixHeat Q hQ).pos _
    rw [greenAt,abs_of_pos (cutoffGreenSymbol_pos ht hh₀)]
    exact cutoffGreenSymbol_le_time hh₀
  obtain ⟨hb,hd⟩ := Step.weights hs hl (tsum_nonneg p.pos) hu p.large hM
  have px := (Wick.cross_step W p ht hQ s).enlarge hb
  have pd := (Wick.square_step W p ht hQ s hh).enlarge hd
  have pr := Step.scalar_step hs hh' ht hC hc ha hk
  have pq := (Step.affine hh' (le_of_eq (abs_of_nonneg (sq_nonneg g))) hw).enlarge
    (le_of_eq (two_mul _).symm)
  simp only [tail_eq,zero_mul,zero_div,add_zero]
  exact (Step.sixth_step pq pr pd px).enlarge (Step.saving hs)

end Critical.Tangent.Origin
