import PaperAlignment.PrefixThermalTripleSeed
import PaperAlignment.PrefixLogPayment

/-! An initial weighted estimate without power losses. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance thinFirst1Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


open OffBall.Source.Boot Force.Mean Force.Mean.PairPath
local notation "μ₀" => (law P : Measure (Space Ω))

theorem log_triple_start_σ (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ) (hm : m.Profiles) (hb : 0 < B) :
    ∀ᶠ N in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, AdmissibleRecord W φ q m L B J b.p →
      b.p.i.length = N →
        fullCost_σ μ₀ ((full b).field 0 (start b)) (start b) tripleOrder ≤ LogBound.budget N 1024 := by
  obtain ⟨D,κ,hD,hκ,hd⟩ := triple_spread_σ W φ m (L+1) B hm
  obtain ⟨H,hH,hh⟩ := triple_height_σ W φ m L J hb
  filter_upwards [hd,hh,LogBound.weighted_bare hD hH hκ
    (by decide : 0 < 3) (by decide) (by decide : 1024 ≤ 2048)] with N h₁ h₂ h₃
  intro s b ha he
  subst N
  exact h₃ (h₁ ha.origin rfl (full b) 0 (Nat.zero_le _) _ (start_region b))
    (h₂ (full b) ha rfl) tripleOrder

end Critical.Shield.Method
