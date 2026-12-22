import PaperAlignment.CommonSiteSolve
import PaperAlignment.CommonSiteRate
import PaperAlignment.CommonShiftVar

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSiteBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Reset LinearFlow LinearFlow.Meter
variable {c₀ : Contact (Space Ω) β}

open Reset.Comparison
theorem site_variance_rate {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)} {φ : UnitTorusMollifier} (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m)
    {ε : ℝ} (he : 1/2 < ε) :
    ∀ᶠ N in atTop, ∀ {R : ℝ} {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
      ⌊A⌋₊ = n → N ≤ A → A ≤ -w.1 → -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w →
      ∀ x₀ : State, (∀ i j, |G w.2.1 i j - G x₀ i j| ≤ 2*(n:ℝ)^(-ε)) →
      g.frozenVar N w w.2.1 ≤ (3/2)*g.frozenVar N w x₀ + 3*(1/(48*N)) := by
  obtain ⟨θ,hθ,ht,h₁⟩ := site_exponent he
  obtain ⟨C,hC,h⟩ := shift_price W φ m B d.profiles hθ.le ht
  obtain ⟨Y,hY⟩ := eventually_atTop.mp h
  filter_upwards [site_window q.beta (lt_trans (by norm_num) he) 1 1,site_rate h₁ C,
    eventually_ge_atTop Y,eventually_ge_atTop (65536:ℝ)] with N hL hN hy hn
  intro R n L A g w hn' ha hl hu hs x₀ hx₀
  obtain ⟨v,_,hx⟩ := hs.gauge
  have ht := g.site_shot hb hβ ha (hl.trans (hs.top.trans hs.short))
  have hu' : -w.1 ≤ (⌊A⌋₊:ℝ)+1 := by rw [hn']; exact hu.le
  have hf : ⌊-w.1⌋₊ = ⌊A⌋₊ := (Nat.floor_eq_iff v.pos.le).mpr
    ⟨(Nat.floor_le g.pos.le).trans hl,by rwa [hn']⟩
  obtain ⟨j,hj,hj'⟩ := v.time_face hb hβ hs.bottom (hs.top.trans hs.short) w.2.1
  obtain ⟨y,i,hi,hP,ha',hb'⟩ := site_solve (v:=v) hx.valid hl hu' hf ht hj hj'
  obtain ⟨hd,hb₀,_⟩ := hL hn' ha
  have hz := site_kinetic_shift (site_kinetic hn hx.valid hs.bottom)
    hβ (fun i j => (hx₀ i j).trans hb₀)
  let p := atState y hx.valid.matrix hx.valid.matrix ha'
    (fun i j => by rw [sub_self,abs_zero]; exact div_nonneg q.beta.le (by norm_num))
  let p' := atState y hx.valid.matrix hz ha' (fun i j => (hx₀ i j).trans hb₀)
  have hc := (hY _ (hy.trans hs.bottom) v hx.valid hi hP hP.short ha' p p' hd hx₀).trans (hN hn' ha)
  have hv := variance_lower_perturbation (measure_lp P p hx.valid.matrix ha')
    (measure_lp P p' hx.valid.matrix ha')
  have hh := hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3)))
  rw [←frozen_measured p hx.valid.matrix rfl,←frozen_measured p' hz rfl,hb',hP.time] at hh
  exact hh

end Gauge
end Critical.Shield.Method.Vary
