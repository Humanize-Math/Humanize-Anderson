import Critical.PairPrefixStart

/-! Initial absolute covariance at the microscopic time on the same
sample, without selecting a mesoscopic cut. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance pairPrefixSurfaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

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

open OffBall.Source.Boot
local notation "μ₀" => (law P : Measure (Space Ω))

theorem start_pair_bound (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ) (hm : m.Profiles) (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, AdmissibleRecord W φ q m L B J b.p →
      b.p.i.length = N → loadAt μ₀ ((full b).field 0 (start b)) 2 (start b) ≤
        C * (coupling b.p.i.strength b.p.i.ε)^2 := by
  obtain ⟨C,γ,hC,hγ,h⟩ := start_spread W φ m L J hm hb
  obtain ⟨A,hA⟩ := spatial_cost (by positivity : 0 < γ/64/16)
  have := hA.bound
  refine ⟨C*(1+A)^7,by positivity,?_⟩
  filter_upwards [h] with N hn
  intro s b ha he
  have ht := (hn ha he).integrate hγ (by positivity) (by decide) (by decide) hA
  rw [show (2*2:ℕ) = 4 from rfl,mul_div_cancel_right₀ _ (by positivity),mul_right_comm C] at ht
  exact ht

end Critical.Shield.Method
