import Critical.SpatialFourthActual
import Critical.MaskOptimizer

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthResolvedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthResolvedProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J : ℝ} {S : Sample Z} {y : Z} {f : UnitTorusL2}

theorem Fourth.Regular.paid (h : Fourth.Regular S y w ξ A β M)
    (hG : matrixCube G (1/8)) (hw : 0 < w) (top : Top S y u w ξ A)
    (eq : S.A y ⟨u,top.dom⟩ + Screen.corr (matrixHeat G hG) (w^2) u = f)
    (hu : ‖u‖ ≤ L) (hf : w^2*‖f‖ ≤ L) :
    Fourth.Cost u (Real.exp (β*M/500)*(2*L)^2) := by
  exact h top (hu.trans (by linarith only [(norm_nonneg _).trans hu]))
    (screened_size _ hw eq hu hf)

/-- Uniform for all heat probes and for a screening matrix independent of
the principal part. The event is chosen before the source and matrix. -/
theorem ScarceAt.fourth_resolved (h : ScarceAt W₀ φ m L B J K) (hC : 0 ≤ C) :
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*M) ∧
        ∀ z ∉ E, ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (R : UnitTorusOperator),
          IsDomainInverse (Local.op (matrixHeat G hG) ((a.pre j).A z) (Real.exp t ^ 2)) R →
          ∀ f : UnitTorusL2, ‖R f‖ ≤ Real.exp t^2*C → ‖f‖ ≤ C →
            (∀ᵐ x ∂ν, ‖f x‖ ≤ C/Real.exp t^2) →
            Fourth.Cost (R f) (Real.exp (β*M/500)*(2*(Real.exp t^2*C))^2) := by
  obtain ⟨ξ,A,hξ,hA,ht⟩ := screened_top (Z:=Space Ω) hC
  filter_upwards [h.fourth hξ.le hA,face_large q.beta] with M hm hs
  intro a j t hM ha hf hp hn
  subst M
  obtain ⟨_,_,ch⟩ := record_channel ha hf hs
  have hw := ch.small.shrink ch.pos (by linarith only [ch.pos])
  obtain ⟨E,hE,hp',he⟩ := hm rfl ha hf hp hn
  refine ⟨E,hE,hp',?_⟩
  intro z hz G hG R hr f hu hf hsize
  have eq := hr.apply_inverse f
  rw [Local.op_apply] at eq
  have top := ht hw hG (hr.inDomain f) eq (fun x => (W_ceiling hw hξ.le x _).trans hu) hsize
  exact Fourth.Regular.paid (he z hz) hG hw.pos top eq hu (mul_le_mul_of_nonneg_left hf (sq_nonneg _))

end Critical.Shield.Spatial
