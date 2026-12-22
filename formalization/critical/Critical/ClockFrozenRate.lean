import Critical.ClockFrozenScan

/-! The reference-change rates at every site strictly below the upper integer edge. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frozenRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem shift_rate (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m) :
    ∃ X : ℝ, ∀ {r : Rules}, X ≤ r.K → ∀ᶠ N in atTop, ∀ {R : ℝ},
      Gain W φ m B J R (rates.height φ β J) N r →
      ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
        ⌊A⌋₊ = n → A ≤ -w.1 → -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w →
        ∀ a : State, |g.clockShift N w a| ≤ sensitivity r.K N r.δ 1 * ‖kinetic a‖ ∧
          ∀ i j, |g.matrixShift N w a i j| ≤ sensitivity r.K N r.δ N * ‖kinetic a‖ := by
  obtain ⟨C,hC,hc⟩ := scan_slope h hb hβ d
  obtain ⟨_,_,he⟩ := face_values h hb hβ d
  obtain ⟨X,hX⟩ := shift_order h hb hβ d
  refine ⟨X,?_⟩
  intro r hk
  have hp := tendsto_rpow_atTop r.power
  have hk' : 1 ≤ r.K := by linarith only [r.size]
  filter_upwards [hc,he,hX,eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (64*r.K),
    hp.eventually (eventually_ge_atTop (max C ((64/d₀)*C)))] with N hc he hX hn hk'' hu
  intro R hg n L A g w hn' hl ht hs u
  obtain ⟨v,_,hv⟩ := hs.gauge
  have hN : 0 < N := by linarith only [hn]
  have hf : ⌊-w.1⌋₊ = ⌊A⌋₊ := by
    rw [hn']
    exact (Nat.floor_eq_iff (hN.le.trans hs.bottom)).mpr
      ⟨(show (n:ℝ) ≤ A by rw [← hn']; exact Nat.floor_le g.pos.le).trans hl,ht⟩
  obtain ⟨j,hj,hj'⟩ := v.time_face hb hβ hs.bottom (hs.top.trans hs.short) w.2.1
  obtain ⟨hi,hi',_⟩ := g.scan_agree (v:=v) hl hf hj hj'
  obtain ⟨hm,hv',_⟩ := g.scan_first (v:=v) hl hf hj hj'
  have hb' := (he hg v hs.bottom hs.top hs.short hv.valid hv.cap _ hi _ hi hi' hi').1
  rw [← hv'] at hb'
  have hG := effective_cube hn hk'' hv.valid hs.bottom
    (hX hk hg v hs.bottom hs.top hs.short hv.valid hv.cap _ hi hi')
  rw [← hm] at hG
  have ha := hc hg g v hl hf hs.bottom hs.top hs.short hv.valid hv.cap (z:=w.2.2) u
  rw [neg_neg] at ha
  have hu' := hu.trans (le_mul_of_one_le_left (Real.rpow_nonneg hN.le _) hk')
  constructor
  · have hh := clock_shift_bound hN hG hb' ha.2 ha.1
    rw [← mul_assoc] at hh
    rw [sensitivity,div_one]
    exact hh.trans (mul_le_mul_of_nonneg_right (le_of_max_le_right hu') (norm_nonneg _))
  · intro i j
    rw [sensitivity,div_mul_eq_mul_div]
    exact (ha.2 i j).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_of_max_le_left hu') (norm_nonneg _)) hN.le)

end Gauge
end Critical.Shield.Method.Vary
