import PaperAlignment.EarlierJointPoint

/-! Simultaneous earlier histories, without requiring the samples to be independent. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2600000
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



open Cloud

private theorem earlier_recent_mono {F : ℕ → C(UnitTorus,ℝ)} {τ : ℝ} {a b : ℕ} (r : Mesh q.setup A τ)
    (ha : 1 ≤ A) (hab : a ≤ b) (h : RecentCells r F k n b) : RecentCells r F k n a := by
  intro j hj hj' x
  obtain ⟨t,ht,hh⟩ := h j hj hj' x
  exact ⟨t,ht,fun l hl he => hh l hl (he.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hab) (r.pos _).le))⟩

theorem earlier_simultaneous (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : β ≤ 1/100000000) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      q.δ ≤ β → ∀ R J : ℝ, ∃ n r : ℕ, ∀ M K₂ θ Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n) + 2
      ∃ g : TrueRule q, ∀ a : ℕ, 0 < a → ∀ᶠ N in atTop, ∀ {A C : ℝ} {s : Gauge W φ m B A} {w : Input}
        (d : Board s w N θ M), Regime C N θ → -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
        withinCap (s.sample w.2.1) P (R*(s.sample w.2.1).i.variance) (s.sample w.2.1).r.k →
        ∃ (D : Set (ℕ → Ω)) (Y : (ℕ → Ω) → ℝ), MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H*A) ∧
        Bound ν₀ a Y (bareCost q A (f*2+4) ((f*2+4)*r)) ∧
        ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        ∃ e : s.Shot y,
          let cut := (⌊A⌋₊:ℝ)^f * Tangent.Radii.radius N A θ 0
          (Real.exp y ≤ cut → d.BareObservation e D n Y) ∧
        (cut ≤ Real.exp y → ∀ X : TangentV, ∃ t : d.TrueTable hk e X Z n g K₂, ∃ E : (ℕ → Ω) → ℝ,
          Bound ν₀ 256 E (Real.exp (-K₂*A)) ∧ SimultaneousPoint D t E) := by
  filter_upwards [sample_history W φ hβ hH,eventually_gt_atTop (0:ℝ)] with B he hb
  intro q m hm hh hδ R J
  obtain ⟨n,hc⟩ := he q m hm hh hδ R J
  obtain ⟨r,hp⟩ := initial_prepared W φ m hb hm.profiles
  refine ⟨n,r,?_⟩
  intro M K₂ θ Z hZ f
  obtain ⟨g,hg⟩ := true_table W φ m B M K₂ θ Z n hZ
  have hg' := integral_rate W φ m B M K₂ θ Z n g hZ
  let i := historyDepth θ (chosenPower Z) (2*n)
  refine ⟨g,?_⟩
  intro a ha
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((hc (max i (f*2+4))).and (hp a ha))
  filter_upwards [hg,hg',eventually_ge_atTop (10:ℝ),eventually_ge_atTop T,point_changes W φ m B,
    reserve_even (by decide : 0 < 128) W φ m B hh] with N h₁ h₁' h₀' ht h₂ h₃ A C s w d hr hw hx hcap
  have hw' : A/2 ≤ -w.1 := (half_le_self s.pos.le).trans_eq hw.symm
  obtain ⟨h₄,h₅⟩ := hT A (ht.trans d.fit.low)
  obtain ⟨h₆,h₇⟩ := h₅ d hw hx
  obtain ⟨Y,hY,hy⟩ := h₇ f
  have hres : d.ThermalReserve 256 := h₃ d hw' h₆
  obtain ⟨D,hD,hp,hq⟩ := h₄ d.room.self_of_nhds hw hx hcap
  have hn := d.fit.positive.le.trans d.fit.low
  refine ⟨D,Y,hD,hp,hY,?_⟩
  intro k hk y hl hu
  obtain ⟨e,_,_⟩ := d.shot_between hk hl hu
  refine ⟨e,?_,?_⟩
  · intro hs
    exact hy hk y e hl hu hs (fun z hz => earlier_recent_mono s.grid hn (le_max_right _ _) (hq z hz))
  intro hs X
  obtain ⟨e',⟨t⟩⟩ := h₁ d hk hr hres hl hu hs X
  obtain ⟨V,hV,hv⟩ := h₁' d hk hr hres hl hu hs X e t
  exact ⟨t,V,hV,simultaneous_earlier t V hr (h₀'.trans d.fit.low) hZ hl hu hs
    (fun z hz => earlier_recent_mono s.grid hn (le_max_left _ _) (hq z hz))
    (h₂ d hk hr hw' hl hu e X) hv⟩

#print axioms earlier_simultaneous
end Board
end Gauge
end Critical.Shield.Method.Vary