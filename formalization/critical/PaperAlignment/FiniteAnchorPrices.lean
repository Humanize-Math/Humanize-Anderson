import PaperAlignment.ReferencePower
import PaperAlignment.FiniteCapped
import PaperAlignment.FiniteAnchorRate
import PaperAlignment.FiniteAnchorVariance

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance anchorPricesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge
open TwoLoop.Physical TwoLoop.Return

variable {tail : TailRange}

open Reset LinearFlow LinearFlow.Meter Reset.Comparison


theorem anchor_variance {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {X Y : Ξ → ℝ} {a D : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hv : variance X μ ≤ 1/8)
    (hxy : variance (X-Y) μ ≤ D*a^2) :
    |variance X μ - variance Y μ| ≤ (1/8+2*D)*a := by
  apply le_of_mul_le_mul_left _ ha
  have hh := variance_weight hx hy ha.le
  exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
    (mul_le_mul (by linarith only [ha'] : 1+a ≤ 2) hxy
      (variance_nonneg _ _) zero_le_two)).trans_eq (by ring))

theorem anchor_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hb : β ≤ 1/100000000) (d : Family m) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ ∀ᶠ N in atTop,
      U/N^2 ≤ 1/64 ∧ V/N^3 ≤ 1/(8*N) ∧
      ∀ {M : ℝ} (v : Gauge W φ m B M) {x z : State} {j : ℕ} {J : ℝ} {y : Contact (Space Ω) β},
        N ≤ M → Trajectory.Body.Safe β J M x → Face (v.sample x) (-N/100) j →
        Solution (v.sample x) j (-N/100) y → y.a.ω = matrixSymbol (G x) →
        PreparedEntry y (-N/100) → Frozen.measuredVar (supply P) y.b (-y.s) x ≤ 1/8 →
        (∀ i l, |G x i l - G z i l| ≤ 1/(⌊M⌋₊:ℝ)^4) →
        (∀ i l, |Frozen.measuredMatrix (supply P) y.b (-y.s) z i l -
          Frozen.measuredMatrix (supply P) y.b (-y.s) x i l| ≤ U/N^2) ∧
        |Frozen.measuredVar (supply P) y.b (-y.s) x -
          Frozen.measuredVar (supply P) y.b (-y.s) z| ≤ V/N^3 := by
  obtain ⟨K,hK,hh⟩ := Reference.measurement_matrix P q.beta
  obtain ⟨D,_,h⟩ := shift_price W φ m B d.profiles
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  obtain ⟨S,hS⟩ := eventually_atTop.mp h
  obtain ⟨U,V,hU,hV,hc⟩ := anchor_cost q.beta (1+matrixPrice (Reference.frequencyFactor β)) K D
  refine ⟨U,V,hU,hV,?_⟩
  filter_upwards [hc,eventually_ge_atTop (65536:ℝ),eventually_ge_atTop S,site_small]
    with N hc hn hs hs'
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hc
  refine ⟨h₅,h₇,?_⟩
  intro M v x z j J y hm hx hj hy ha hp hv hz
  have hN : 2 ≤ N := by linarith only [hn]
  have hdz : ∀ i l, |G x i l - G z i l| ≤ gaugeRadius N :=
    fun i l => (hz i l).trans (anchor_range hN hm)
  have he := site_kinetic_shift (site_kinetic hn hx hm) hb (fun i l => (hdz i l).trans h₁)
  let p := atState y hx.matrix hx.matrix ha (fun i j => by
    rw [sub_self,abs_zero]; exact div_nonneg q.beta.le (by norm_num))
  let p' := atState y hx.matrix he ha (fun i j => (hdz i j).trans h₁)
  constructor
  · intro i l
    have h₀' : ∀ i j, |p'.G i j - p.G i j| ≤ gaugeRadius N := by
      intro i j
      rw [abs_sub_comm]
      exact hdz i j
    rw [site_matrix_at p' he rfl,site_matrix_at p hx.matrix rfl]
    exact (hh hp hs' p' p h₀ h₀' x hx.matrix ha rfl i l).trans h₄
  have hd := hS _ (hs.trans hm) v hx hj hy hy.short ha p p' h₀ hdz
  rw [h₃] at hd
  rw [Frozen.measuredVar,frozen_measured p hx.matrix rfl] at hv
  rw [Frozen.measuredVar,Frozen.measuredVar,frozen_measured p hx.matrix rfl,frozen_measured p' he rfl]
  have hp₀ : 0 < N := by linarith
  exact (anchor_variance (by positivity) h₂ (measure_lp P p hx.matrix ha)
    (measure_lp P p' hx.matrix ha) hv hd).trans h₆

end Gauge
end Critical.Shield.Method.Vary
