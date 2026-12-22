import Critical.OrdinarySeedSpread

/-! Initial projected mean, uniform in the later test radius. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance naturalInitialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 280000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length
open Force Force.Mean



open Boot


theorem mean_seed_order (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (hmv : MovingProbes m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      AdmissibleRecord W φ q m L B J v.p → v.p.i.length = l → ∀ y, r.logRadius 0 ≤ y →
      Mean.price (supply P) (r.field 0 (r.logRadius 0)) y ≤ D/l := by
  obtain ⟨C,hC,h⟩ := initial_transport
  obtain ⟨U,hU,hu⟩ := Mean.clear
  obtain ⟨T,η,hT,hη,ht⟩ := mean_seed_spread W φ m L B J
  obtain ⟨R,hR,hs⟩ := Mean.read_weight hη
  refine ⟨C*(U*(R*T)),by positivity,?_⟩
  filter_upwards [ht] with l hp
  intro s v r ho hl y hy
  subst l
  have hx : r.logRadius 0 ∈ Icc (r.logRadius 0) (r.logRadius (0+1)) :=
    ⟨le_rfl,r.ordered 0 (Nat.zero_le _)⟩
  have hv := r.mean_valid ho.origin hmv (Nat.zero_le _) hx
  have hh := hs (mul_nonneg hT (pow_nonneg (tiny_pos v.p.i.length_pos).le _))
    (hv.measured.cont (supply P) (peeling (r.logRadius 0))) (hp r ho rfl)
  have he := hu (r.logRadius 0) _ (Mean.first_cont (supply P) (r.logRadius 0) hv.measured)
  refine (h hy hv).trans ((mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hh hU)) hC).trans_eq ?_)
  rw [tiny_512 v.p.i.length_pos]
  ring

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
