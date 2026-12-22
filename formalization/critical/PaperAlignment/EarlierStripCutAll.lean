import PaperAlignment.EarlierStripCutJoin

/-! Physical earlier-boundary integrals with absolute coefficient mass and an arbitrary exponential remainder. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripCutAllUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5800000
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



variable {Z K₂ y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus



theorem earlier_cells_trial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : β ≤ 1/100000000) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      q.δ ≤ β → ∀ R J : ℝ, ∃ n r : ℕ, ∀ M K₂ θ Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n) + 2
      ∃ g : TrueRule q, ∀ a : ℕ, 0 < a → ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ 1/32 →
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {s : Gauge W φ m B A} {w : Input}
        (d : Board s w N θ M), Regime C N θ →
        d.good ⊆ d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) → -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
        withinCap (s.sample w.2.1) P (R*(s.sample w.2.1).i.variance) (s.sample w.2.1).r.k →
        ∃ (D : Set (ℕ → Ω)) (Y : (ℕ → Ω) → ℝ), MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H*A) ∧
        Bound ν₀ a Y (bareCost q A (f*2+4) ((f*2+4)*r)) ∧
        ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        ∃ e : s.Shot y,
          let cut := (⌊A⌋₊:ℝ)^f * Tangent.Radii.radius N A θ 0
          (Real.exp y ≤ cut → d.BareObservation e D n Y) ∧
        (cut ≤ Real.exp y → ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
          let X := Tangent.Match.trial a₁ b₁ w.2.1.2.1 x
          let U := trialInput w.2.1.2.1 (⌊A⌋₊:ℝ) x
          ∃ t : d.TrueTable hk e X Z n g K₂, ∃ E : (ℕ → Ω) → ℝ,
          Bound ν₀ 256 E (Real.exp (-K₂*A)*U) ∧ StripCutPoint D t E hδ) := by
  filter_upwards [earlier_simultaneous W φ hβ hH] with B he
  intro q m hm hh hδ R J
  obtain ⟨n,r,hc⟩ := he q m hm hh hδ R J
  refine ⟨n,r,?_⟩
  intro M K₂ θ Z hZ f
  obtain ⟨g,hg⟩ := hc M K₂ θ Z hZ
  refine ⟨g,?_⟩
  intro a ha δ hd hd'
  have hg' := strip_cut_rate W φ m B M K₂ θ Z n g hZ hd hd'
  filter_upwards [hg a ha,hg',eventually_ge_atTop (10:ℝ),
    reserve_even (by decide : 0 < 128) W φ m B hh] with N h₁ h₂ h₃ h₄ A C s w d hr hs₀ hw hx hcap
  have hw' : A/2 ≤ -w.1 := (half_le_self s.pos.le).trans_eq hw.symm
  have hv : ‖w.2.1.2.1‖ ≤ 1 := by
    have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg]
    have hh : w.2.1.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  have hres : d.ThermalReserve 256 := h₄ d hw' hv
  obtain ⟨D,Y,hD,hp,hY,hy⟩ := h₁ d hr hw hx hcap
  refine ⟨D,Y,hD,hp,hY,?_⟩
  intro k hk y hl hu
  obtain ⟨e,hs,ht⟩ := hy hk y hl hu
  refine ⟨e,hs,?_⟩
  intro hs' a₁ b₁ ha₁ hb₁ x X U
  have hw₀ : w ∈ Plate β (J/2) A := by
    change A ≤ -w.1 ∧ -w.1 ≤ (⌊A⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*(J/2)) (-w.1) w.2.1
    rw [hw,show 2*(J/2) = J by ring]
    exact ⟨le_rfl,(Nat.lt_floor_add_one A).le,hx⟩
  have ha₀ := s.pos
  have hp₀ := Real.pi_pos.trans_le hx.strength.1
  have hg₀ := pos_of_mul_pos_left hp₀ (Real.sqrt_nonneg _)
  have hc₀ : w.2.1.2.1 * Real.sqrt A ≤ 8 :=
    hx.strength.2.trans (by linarith only [Real.pi_le_four])
  have hq₀ := pow_le_pow_left₀ hp₀.le hc₀ 2
  rw [mul_pow,Real.sq_sqrt ha₀.le] at hq₀
  have hq : w.2.1.2.1^2 * N ≤ 64 :=
    (mul_le_mul_of_nonneg_left d.fit.low (sq_nonneg _)).trans (by linarith only [hq₀])
  have hn₁ : (1:ℝ) ≤ ⌊A⌋₊ := by linarith only [s.large,Nat.lt_floor_add_one A]
  have hX := d.trial_budget_floor hw₀ hr hg₀ hq ha₁ hb₁ hn₁ (Nat.floor_le s.pos.le) x
  obtain ⟨t,V,hV,he⟩ := ht hs' X
  obtain ⟨E,hE,hE'⟩ := h₂ d hk hr hres hl hu hs' X hX e t
  exact ⟨t,E,hE,strip_cut_point t E hd hr (h₃.trans d.fit.low) hZ hl hu hs₀ he hE'⟩

#print axioms earlier_cells_trial
end Board
end Gauge
end Critical.Shield.Method.Vary
end