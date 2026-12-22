import PaperAlignment.PrefixMirrorLaw
import PaperAlignment.PrefixEvenCap
import PaperAlignment.PrefixLogPhysical

/-! The covariance entering the first arc is even in relative
coordinates for the actual clipped noise and every matrix in the cube. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance mirrorWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length

variable {r : Track v}


open Force Force.Mean Force.Mean.PairPath
variable {A R U T : ℝ}

theorem seed_even (v : Visit (law P : Measure (Space Ω)) scope) (h : v.p.Origin W φ L B) :
    (full v).SeedEven := by
  intro z
  have he : Segment.site coarseCovarianceOrder (-z) =
      Neg.neg ∘ Segment.site coarseCovarianceOrder z := by
    funext j
    unfold Segment.site
    simp only [Function.comp_apply]
    generalize coarseCovarianceOrder j = k
    refine Fin.cases ?_ (fun u => ?_) k
    · simp
    · simp
  unfold curve
  rw [Function.comp_apply,Function.comp_apply,he]
  exact Boot.initial_tensor_even (v:=v) h _

end Critical.Shield.Alarm.OffBall.Source.Scan.Track

namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance residualInteriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}

variable {R C D M Ψ : ℝ}
local notation "n₀" => a.i.length
local notation "t₀" => a.r.logPoint 0



theorem prefix_remainder (h : PeelControl W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ j ≤ a.r.k, priorSafe a P j →
      ∀ x ∈ a.r.arc j,
      nearCap a P (rates.height φ β J*a.i.variance) (coupling a.i.strength a.i.ε) j x →
      PaperRemainder P a j x C D := by
  obtain ⟨C,D,hC,hD,h₀⟩ :=
    even_under_cap h hu hm hmv hb (fun {_} v ho => Track.seed_even v ho)
  refine ⟨C*2^66,D*2^66,by positivity,by positivity,?_⟩
  filter_upwards [h₀,eventually_ge_atTop (10:ℝ)] with N hf hn
  intro a ha hr j hj hp x hx hc
  subst N
  obtain ⟨hv,hw⟩ := hf rfl hr j hj (.inl rfl) hp x hx hc
  exact paper_charges hn hr.corridor hC hD hv hw

end MeanPath
end Critical.Shield.Method

#print axioms Critical.Shield.Method.MeanPath.prefix_remainder
