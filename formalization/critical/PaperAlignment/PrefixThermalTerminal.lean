import PaperAlignment.PrefixThermalUnits
import PaperAlignment.PrefixMirrorStart

/-! Mean and covariance remainders for one smoothing convention throughout, including either face of every change. -/
noncomputable section

namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance thinTerminal1Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : ThermalRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}

variable {R C D M Ψ : ℝ}
local notation "n₀" => a.i.length
local notation "t₀" => a.r.logPoint 0



theorem prefix_remainder_σ (h : PeelControl_σ W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ j ≤ a.r.k, priorSafe a P j →
      ∀ x ∈ a.r.arc j,
      nearCap a P (rates.height φ β J*a.i.variance) (coupling a.i.strength a.i.ε) j x →
      PaperRemainder_σ P a j x C D := by
  have hi : ResidualAt_σ W φ m L B J rates (fun t => Real.exp (-t)^2) false := by
    obtain ⟨C,D,hC,hD,h₀⟩ := log_interior_σ h hu hm hmv hb
    refine ⟨C,D,hC,hD,?_⟩
    filter_upwards [h₀] with N hf
    intro a ha hr j hj h
    exact hf ha hr j (h.resolve_left (by decide))
  obtain ⟨C,D,hC,hD,h₀⟩ := close_projection_faces_σ hm (fun _ => sq_nonneg _) hi
  refine ⟨C*2^66,D*2^66,by positivity,by positivity,?_⟩
  filter_upwards [h₀,eventually_ge_atTop (10:ℝ)] with N hf hn
  intro a ha hr j hj hp x hx hc
  subst N
  obtain ⟨hv,hw⟩ := hf rfl hr j hj (.inl rfl) hp x hx hc
  exact paper_charges_σ hn hr.corridor hC hD hv hw

end MeanPath
end Critical.Shield.Method

#print axioms Critical.Shield.Method.MeanPath.prefix_remainder_σ
