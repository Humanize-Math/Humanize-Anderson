import PaperAlignment.EarlierFocusedSigma
import PaperAlignment.EarlierFocusedBasePhysical

/-! Physical estimates covering the first polynomial window and all subsequent blocks in one quantifier order. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedAllBlocksUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}
variable {τ T S F₀ : ℝ} {a₀ : PulseInitial q} {g₁ g₂ : ℕ}

theorem jump_enlarge {e : s.Shot y} {a b : ℕ} (hA : 1 ≤ A)
    (hQ : 0 ≤ d.paperMajor X H₁ k) (hab : a ≤ b) (ht : γ ≤ τ)
    (h : d.JumpPaper e X k a H₁ K₀ τ ∧ d.JumpRare e X k (a+1) H₁) :
    d.JumpPaper e X k b H₁ K₀ γ ∧ d.JumpRare e X k (b+1) H₁ := by
  have ha := zero_le_one.trans hA
  constructor
  · intro l hl hl' hl₀ p V u hu S
    obtain ⟨h₁,h₂⟩ := h.1 hl hl' hl₀ p u hu
    have hh := add_le_add (mul_le_mul (pow_le_pow_right₀ hA hab)
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right ht hu))) hQ) (by positivity) (by positivity))
      (le_refl (Real.exp (-(K₀+2)*A)*H₁))
    exact ⟨fun hd => (h₁ hd).mono hh,fun U hU => (h₂ U hU).mono hh⟩
  intro l hl hl' hl₀ p V
  have h₁ := (h.2 hl hl' hl₀ p).1.mono
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (Nat.succ_le_succ hab)) hQ)
  exact ⟨h₁,fun v o {ι} I S hI he => jump_rare_input (zero_lt_one.trans_le hA) hQ h₁ I S hI he⟩

set_option maxHeartbeats 6900000

theorem jump_every_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X‖ ≤ H →
            d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H := by
  filter_upwards [jump_initial_physical W φ m hβ,jump_support_physical W φ m hβ] with B hs hl
  intro K u hsetup hcover hsc family hh hδ hgauge K₀ hK hK'
  filter_upwards [hs hsetup hcover hsc family hh hδ hgauge K₀ hK hK',
    hl hsetup hcover hsc family hh hδ hgauge K₀ hK hK'] with R hs hl
  filter_upwards [hs,hl] with J hs hl
  obtain ⟨n,hl⟩ := hl
  intro θ hθ M
  let f := largePower θ (chosenPower 30) (2*n) + 2
  obtain ⟨b,γ,hγ,hl⟩ := hl hθ M 30 le_rfl
  obtain ⟨a,τ,hτ,hs⟩ := hs hθ M f
  refine ⟨max a b,min τ γ,lt_min hτ hγ,?_⟩
  filter_upwards [hs,hl] with N hs hl
  intro A C x₀ s d hr hx hrun hfilter k hk y h₁ h₂ e X H hX
  have hA := d.fit.positive.le.trans d.fit.low
  have hQ := (d.charge_nn hk.le X).trans
    (d.charge_le_paperMajor hk.le X ((norm_nonneg _).trans hX))
  rcases le_total (Real.exp y) ((⌊A⌋₊:ℝ)^f * Tangent.Radii.radius N A θ 0) with hcut | hcut
  · exact jump_enlarge (e:=e) hA hQ (le_max_left a b) (min_le_left τ γ)
      (hs d hr hx hrun hfilter hk y h₁ h₂ hcut e X hX)
  exact jump_enlarge (e:=e) hA hQ (le_max_right a b) (min_le_right τ γ)
    (hl d hr hx hrun hfilter hk y h₁ h₂ hcut e X hX)

#print axioms jump_every_window

theorem jump_all_blocks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧ ∀ v o : ℕ,
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X‖ ≤ H →
            d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H ∧ d.JumpSuppression e X k v o H := by
  filter_upwards [jump_every_window W φ m hβ,eventually_gt_atTop (0:ℝ)] with B hp hb
  intro K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  filter_upwards [hp hs hcover hsc family hh hδ hgauge K₀ hK hK',
    jump_trigger_estimate W φ m family hh hb hδ hβ] with R hp ht
  filter_upwards [hp,ht] with J hp ht
  intro θ hθ M
  obtain ⟨a,τ,ht',hp⟩ := hp hθ M
  refine ⟨a,τ,ht',?_⟩
  intro v o
  filter_upwards [hp,ht (a+1+v+o)] with N hp ht
  intro A C x₀ s d hr hx hrun hfilter k hk y hl hu e X H hX
  obtain ⟨h₁,h₂⟩ := hp d hr hx hrun hfilter hk y hl hu e X hX
  refine ⟨h₁,h₂,?_⟩
  intro l hj hj' hl₀ p V ι I S hI he
  exact (h₂ hj hj' hl₀ p).2 v o I S hI (fun i hi => ht d hr hx hrun hk y hl hu e (he i hi))

#print axioms jump_all_blocks


variable [HeatRatio]

theorem jump_all_blocks_ratio (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧ ∀ v o : ℕ,
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X‖ ≤ H →
            d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H ∧ d.JumpSuppressionRatio e X k v o H := by
  filter_upwards [jump_every_window W φ m hβ,eventually_gt_atTop (0:ℝ)] with B hp hb
  intro K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  filter_upwards [hp hs hcover hsc family hh hδ hgauge K₀ hK hK',
    jump_trigger_ratio_estimate W φ m family hh hb hδ hβ] with R hp ht
  filter_upwards [hp,ht] with J hp ht
  intro θ hθ M
  obtain ⟨a,τ,ht',hp⟩ := hp hθ M
  refine ⟨a,τ,ht',?_⟩
  intro v o
  filter_upwards [hp,ht (a+1+v+o)] with N hp ht
  intro A C x₀ s d hr hx hrun hfilter k hk y hl hu e X H hX
  obtain ⟨h₁,h₂⟩ := hp d hr hx hrun hfilter hk y hl hu e X hX
  refine ⟨h₁,h₂,?_⟩
  intro l hj hj' hl₀ p V ι I S hI he
  exact (h₂ hj hj' hl₀ p).2 v o I S hI (fun i hi => ht d hr hx hrun hk y hl hu e (he i hi))

#print axioms jump_all_blocks_ratio


end Board
end Gauge
end Critical.Shield.Method.Vary