import Critical.TransitSeedFace
import Critical.ResetPayments

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBorderLimitInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}

open Critical.Shield.Reset
namespace Border


/-- Lower semicontinuity of the probability of hitting an open set. -/
theorem hit_limit {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} {U : ℕ → Set X} {b : ℕ → ℝ} {a : ℝ} (hb : Tendsto b atTop (𝓝 a))
    (h : ∀ᵐ z ∂μ, z ∈ E → ∀ᶠ n in atTop, z ∈ U n)
    (hu : ∀ n, μ.real (U n) ≤ b n) : μ.real E ≤ a := by
  let V (n : ℕ) := {z | ∀ k ≥ n, z ∈ U k}
  have hm : Monotone V := fun _ _ he _ hz k hk => hz k (he.trans hk)
  have he : E ≤ᵐ[μ] ⋃ n, V n := by
    filter_upwards [h] with z hz h'
    exact mem_iUnion.mpr (eventually_atTop.mp (hz h'))
  have hμ : Tendsto (fun n => μ.real (V n)) atTop (𝓝 (μ.real (⋃ n, V n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hm)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)).trans
    (le_of_tendsto_of_tendsto hμ hb (.of_forall fun n =>
      (measureReal_mono (show V n ⊆ U n from fun _ hz => hz n le_rfl)).trans (hu n)))

def Checks (P : ProbabilityMeasure Ω) {t : ℝ} (hp : 0 < t)
    (H : Space Ω → C(UnitTorus, ℝ)) (b : ℝ) : Prop :=
  let tile := (Seed.cover (Real.sqrt_pos.mpr hp)).some
  ∀ u : Fin tile.n, (law P : Measure (Space Ω)).real
    {ω | ∃ z, tile.label z = u ∧ H ω z ≠ 0} ≤ b

theorem Checks.lim {t : ℝ} {hp : 0 < t}
    {H : ℕ → Space Ω → C(UnitTorus, ℝ)} {F : Space Ω → C(UnitTorus, ℝ)}
    {b : ℕ → ℝ} {a : ℝ} (hb : Tendsto b atTop (𝓝 a))
    (hf : ∀ᵐ z ∂(law P : Measure (Space Ω)), Tendsto (fun n => H n z) atTop (𝓝 (F z)))
    (h : ∀ n, Checks P hp (H n) (b n)) : Checks P hp F a := by
  intro u
  refine hit_limit hb ?_ (fun n => h n u)
  filter_upwards [hf] with ω hω
  rintro ⟨z,hz,hne⟩
  have hv : Continuous (fun u : C(UnitTorus, ℝ) => u z) := continuous_eval_const z
  have ht := (hv.continuousAt.tendsto.comp hω).eventually (eventually_ne_nhds hne)
  exact ht.mono fun _ he => ⟨z,hz,he⟩

end Border
end Critical.Shield.Method.Vary
