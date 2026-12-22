import Critical.ClockFrozenActual

/-! The reference-change rates at every site strictly below the upper integer edge. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frozenCompleteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem shift_derivative (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m) :
    ∃ X : ℝ, ∀ {r : Rules}, X ≤ r.K → ∀ᶠ N in atTop, ∀ {R : ℝ},
      Gain W φ m B J R (rates.height φ β J) N r →
      ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
        ⌊A⌋₊ = n → A ≤ -w.1 → -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w →
        g.Differentiated N w := by
  obtain ⟨_,_,he⟩ := face_values h hb hβ d
  obtain ⟨X,hX⟩ := shift_order h hb hβ d
  refine ⟨X,?_⟩
  intro r hk
  filter_upwards [he,hX,eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (64*r.K)] with N he hX hn hk''
  intro R hg n L A g w hn' hl ht hs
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
  have hs₀ : g.grid.logPoint 0 ≤ -N/100 := by
    have hh := (v.sample w.2.1).r.logPoint_mono (Nat.zero_le j)
    have h₀ := hh.trans hj'.1
    have hy := (g.rolling_sync v w.2.1 hl hf).start
    change (g.rolling (-w.1) w.2.1).r.logPoint 0 ≤ _
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),(g.rolling (-w.1) w.2.1).r.start,hy]
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),(v.sample w.2.1).r.start] at h₀
    exact h₀
  have hs₁ : -N/100 ≤ g.grid.logPoint g.grid.k := by
    have hy := hj'.2.trans ((v.sample w.2.1).r.log_terminal _)
    change -N/100 ≤ (g.rolling (-w.1) w.2.1).r.logPoint (g.rolling (-w.1) w.2.1).r.k
    rw [final_radius] at hy ⊢
    exact hy.trans (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.beta.le))
  have hs' : ‖kinetic w.2.1‖ < 1/8 :=
    lt_of_le_of_lt (hv.valid.small.trans (one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 64)
      (Real.le_sqrt_of_sq_le (by linarith only [hn,hs.bottom])))) (by norm_num)
  exact g.frozen_actual hv.valid hl (by rw [hn'];exact ht.le)
    hs₀ hs₁ hs' hG (lt_of_lt_of_le (by positivity) hb')

end Gauge
end Critical.Shield.Method.Vary
