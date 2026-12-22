import Critical.ClockDiagonalRay
import Critical.ScoreExclusion
import Critical.ResetRates

/-! Probability of the exceptional histories at the first scan. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



theorem safe_diagonal (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {B J R : ℝ} (hβ : β ≤ 1/100000000)
    (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ N in atTop, Core W φ m B J R N →
      ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
        ⌊A⌋₊ = n → N ≤ A → A ≤ -w.1 → -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w →
        ∀ (_p : g.Shot (-N/100)) (h : g.Room w),
          (ν₀).real (h.safe (g.grid.firstFace (-N/100)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A) := by
  obtain ⟨T,ht⟩ := hc
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop |q.setup.loss.K|,
    eventually_ge_atTop (0:ℝ)] with N hT hk hN
  intro hd n L A g w hn ha hu hn' hs p h
  obtain ⟨v,_,hv⟩ := hs.gauge
  have hf : ⌊-w.1⌋₊ = ⌊A⌋₊ := (Nat.floor_eq_iff v.pos.le).mpr
    ⟨(Nat.floor_le g.pos.le).trans hu,by rwa [hn]⟩
  have hl : -N/100 ≤ -β*L := by
    linarith only [mul_le_mul_of_nonneg_right hβ hN,mul_le_mul_of_nonneg_left hs.short q.beta.le,hN]
  have hx : -N/100 ≤ -β*(-w.1) :=
    hl.trans (mul_le_mul_of_nonpos_left hs.top (neg_nonpos.mpr q.beta.le))
  have he := hd g ha h v hu hf hv.valid p hx (fun i hi t hi' ht' => hv.cap i hi t hi' (ht'.trans hl))
  refine h.safe_price p.bound (hk.trans ha) ?_ he
  have hl' : h.data.i.length = -w.1 := record_length h.pos w.2.1
  have hh := ht h.data.i (hT.trans (ha.trans (hu.trans hl'.ge))) h.data.size.strength
  refine hh.trans (Real.exp_le_exp.mpr ?_)
  rw [show crudePrice m+2+1 = crudePrice m+3 by ring]
  exact mul_le_mul_of_nonpos_left (hu.trans hl'.ge)
    (by linarith only [crudePrice_ge m,abs_nonneg m.badRate])

end Gauge
end Critical.Shield.Method.Vary
