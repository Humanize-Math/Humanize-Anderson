import PaperAlignment.MajActual
import Critical.AnnulusFrozenOU

/-! The Mehler semigroup and the actual local Gaussian primitive,
at all real p ≥ 2. -/
noncomputable section
namespace Critical.Majorant
open MeasureTheory Filter Set ProbabilityTheory Critical.Tangent.Even
open Critical.Tangent.Even.Pieces Critical.Shield.Alarm.OffBall PAM4D FixedMass
open scoped ENNReal Topology FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Ω Λ Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Δ]
  {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {π : Measure Λ} {ξ : Measure Δ} [IsProbabilityMeasure ξ] [SFinite π]
  {p a b r ρ : ℝ} {F R : Pieces.Tape → ℝ} {Y : Λ → Pieces.Tape → ℝ}
local notation "μ" => tapeLaw W
local notation "ν" => (Seed.product P : Measure (ℕ → Ω))

open Critical.Tangent.Cylindrical Critical.Tangent.Turn
open scoped ScoreNoise ContinuousMap

theorem BallSeries.mehler_rms (h : BallSeries W π ρ p F a b r Y R)
    (hp : 2 ≤ p) (t : ℝ) :
    BallSeries W π ρ p
      (fun z => Real.sqrt (∫ d, ‖F (roll t (z,d))‖^2 ∂μ)) a b r
      (fun l => (mehler W t).smooth (Y l)) ((mehler W t).smooth R) :=
  h.smooth hp (mehler W t)

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {J : RealTorusL2 →L[ℝ] E} {g : E → ℝ} {S : (ℕ → Ω) → E}
    {n : ℕ} {k : RealTorusL2 →ₗᵢ[ℝ] Channel.Directions n}

theorem HasSeries.ou (h : HasSeries W π ρ p (fun z => g (S z)) a b r)
    (hp : 2 ≤ p)
    (hs : (Channel.joint W n).Test S (J.comp k.toContinuousLinearMap.adjoint))
    (hi : MemLp S 2 ν) (hg : Measurable g) :
    HasSeries W π ρ p (hs.ou W hi g) (stop*a) (stop*b) (stop*r) := by
  obtain ⟨F,Y,R,h,hv⟩ := h
  obtain ⟨u⟩ := realize hs
  have hm := hg.comp u.meas
  have hh : ∀ᵐ z ∂μ, ‖(g ∘ u.read) z‖ ≤ F z := by
    rw [tapeLaw,ae_map_iff (project_meas W).aemeasurable (measurableSet_le hm.norm h.measured)]
    filter_upwards [hv,u.version] with z hz hu
    rwa [Function.comp_apply,hu]
  have hQ := h.smaller hm.norm (fun _ => norm_nonneg _) hh
  refine ⟨_,_,_,(hQ.smooth hp (orbit W)).scaled (by linarith : 0 < p) stop_pos.le,?_⟩
  letI : IsProbabilityMeasure ((ν).map S) := isProbabilityMeasure_map hs.measured.aemeasurable
  let d := Classical.choice (hs.have_fresh W hi)
  filter_upwards [fresh_orbit u hg hs.measured d] with z hz
  change ‖k (d.potential g (S z))‖ ≤ stop * (orbit W).smooth (fun x => ‖g (u.read x)‖) (project W z)
  rw [k.norm_map]
  simpa only [Transform.smooth,root,Function.comp_apply,Real.norm_of_nonneg (norm_nonneg _)] using hz

local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem HasSeries.primitive (hp : 2 ≤ p)
    (j : Fin n → Channel) (l : RealTorusL2 →ₗᵢ[ℝ] Channel.Directions n)
    {G : Raw.Tape j → ℝ} (hg : Measurable G)
    (h : HasSeries W π ρ p (fun z => G (Raw.localField W j l z)) a b r) :
    HasSeries W π ρ p (Raw.primitive W j l G)
      ((Real.pi/2)*a) ((Real.pi/2)*b) ((Real.pi/2)*r) :=
  h.ou hp (Raw.local_test W j l) (Raw.local_square W j l) hg

#print axioms BallSeries.mehler_rms
#print axioms HasSeries.primitive
end Critical.Majorant