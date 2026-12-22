import PaperAlignment.PowerSigmaRawCompare
import PaperAlignment.PowerSigmaCumulant

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sigmaRawStatementFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

open Board Channel




open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus

/-- Uniform physical gradient, exterior tail, and full two-sample
comparison including the feedback of all earlier amplitudes. Both sides
of interior insertions and the terminal incoming face are permitted. -/
theorem T_grad_sigma_raw (σ₀ : ℝ) (hσ : 0 < σ₀) (hlim : σ₀ < 1/32)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (Q K₀ : ℝ) (hK : 0 ≤ K₀) :
    letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ χ : ℝ, 0 < χ →
      ∃ κ δ C : ℝ, 0 < κ ∧ 0 < δ ∧ 0 < C ∧ ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A) (x : State),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      ∃ h : s.Room (-A,x,0),
      ∀ l : ℕ, (l:ℝ) ≤ Real.exp A →
      ∀ (t : Fin l → ℝ) (y : ∀ i, MarkSite s (t i)),
        (∀ i, t i ≤ -β*A) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-Q*A) ∧
        (∀ z ∉ E, ∀ i, h.FaceGradientRatio (y i) z κ (x.2.1*A^χ)) ∧
        ∀ z ∉ E, ∀ z' ∉ E, ∀ i, h.ComparedRaw (y i) z z' δ K₀ χ C := by
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  filter_upwards [T_grad_ratio W φ Q K₀ hK] with β hβ
  filter_upwards [hβ] with B hb
  obtain ⟨q,m,hg,hr⟩ := hb
  refine ⟨q,m,hg,?_⟩
  filter_upwards [hr] with R hR
  filter_upwards [hR] with J hJ
  intro χ hχ
  obtain ⟨κ,δ,hκ,hδ,ha⟩ := hJ χ hχ
  let c := min (κ/8) (δ/128)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨κ,c,2*Real.exp (c * rawRadius φ m B),hκ,hc,by positivity,?_⟩
  filter_upwards [ha] with A hA
  intro s x hx hf
  obtain ⟨h,hh⟩ := hA s x hx hf
  refine ⟨h,?_⟩
  intro l hl t y hmax
  obtain ⟨E,hE,hp,hpoint,hpair⟩ := hh l hl t y hmax
  choose G he hraw using fun i => raw_event h (site_lt (y i))
  let F := ⋃ i, (G i)ᶜ
  have hn : (ν₀) F = 0 := measure_iUnion_null he
  let U := toMeasurable ν₀ F
  have hu : (ν₀).real U = 0 := by
    simp only [Measure.real,U,measure_toMeasurable,hn,ENNReal.toReal_zero]
  have hgood {z} (hz : z ∉ U ∪ E) (i : Fin l) : z ∈ G i := by
    by_contra ht
    exact hz (Or.inl (subset_toMeasurable _ _ (Set.mem_iUnion.mpr ⟨i,ht⟩)))
  refine ⟨U ∪ E,(measurableSet_toMeasurable _ _).union hE,?_,?_,?_⟩
  · have hs := measureReal_union_le (μ:=ν₀) U E
    rw [hu,zero_add] at hs
    exact hs.trans hp
  · exact fun z hz => hpoint z (fun he => hz (Or.inr he))
  intro z hz z' hz' i
  have hg₀ : 0 < x.2.1 := pos_of_mul_pos_left (Real.pi_pos.trans_le hx.strength.1)
    (Real.sqrt_nonneg _)
  have hz₀ : z ∉ E := fun he => hz (Or.inr he)
  have hz₁ : z' ∉ E := fun he => hz' (Or.inr he)
  exact compare_raw hκ hδ hg₀.le (hpoint z hz₀ i) (hpoint z' hz₁ i)
    (hpair z hz₀ z' hz₁ i) (hraw i z (hgood hz i) z' (hgood hz' i))

end Room
end Gauge
end Critical.Shield.Method.Vary
end

