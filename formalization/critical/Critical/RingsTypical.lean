import Critical.RingsRows
import Critical.AlarmBridgeRows

/-! The two quantitative inputs used for propagation along a tape
are each consequences of existing estimates on physical histories. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ringsTypicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace MassRay
variable (b : MassRay W φ m B N) {c v : ℝ} {k : ℕ}

variable {rates : Contact.Rates} {scope : Course (Space Ω) m → Prop}


theorem typical (h : SurveyBounds W φ m (2+1) B scope (|m.badRate|+12))
    (hb : 0 < B) :
    ∃ (J p : ℕ) (K : ℝ), ∀ᶠ N in atTop, Rings.Wide q.setup J p K N ∧
      ∀ (b : MassRay W φ m B N) {c : ℝ}, scope (b.courseAt c) → b.tested c →
        m.Typical W φ b.p.i b.r b.start.good.2.1.1 (Along.cube b.p) c K J p := by
  obtain ⟨κ,hκ,T,hs⟩ := h.small
  obtain ⟨d⟩ := h.family
  obtain ⟨J,_,hcloud⟩ := m.cloud_rare W φ d.profiles (by norm_num : (0:ℝ) ≤ 2+1)
    hb (by positivity : 0 ≤ |m.badRate|+2) hκ hκ
  obtain ⟨K,hK,hpack⟩ := m.packing_rare W φ d.profiles (by norm_num : (0:ℝ) ≤ 2+1)
    hb (|m.badRate|+2)
  obtain ⟨p,hwide⟩ := Rings.wide q.setup J hK.le
  refine ⟨J,p,K,?_⟩
  filter_upwards [hwide,hcloud p,hpack (packingPower J p+1),eventually_ge_atTop T,
    eventually_ge_atTop (2:ℝ)] with N hw hc hp hl hn
  refine ⟨hw,?_⟩
  intro b c hg ht
  have hr := h.origin _ hg
  have hi := hs N b.p.i c b.margin (Along.cube b.p) b.start.good.2.1.1 b.r
    (hl.trans b.p.size.length.ge) hg
  rw [show |m.badRate|+12 = |m.badRate|+2+10 by ring] at hi
  have hc' := hc (x := b.margin) (c := c) (Along.cube b.p) b.start.good.2.1.1 b.r hr ht hi
  have hp' := hp (x := b.margin) (c := c) (Along.cube b.p) b.start.good.2.1.1 b.r hr ht
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hc' hp').trans ?_))
  · intro z hz
    exact not_and_or.mp hz
  rw [← two_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_right_comm,
    show (2:ℝ)*2 = 4 by norm_num]
  refine (mul_le_mul_of_nonneg_right (show 4 ≤ Real.exp (2*N) by
    linarith only [Real.add_one_le_exp (2*N),hn]) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self m.badRate)
    (by linarith only [hn] : 0 ≤ N)]

theorem rows_of_bounds (norms : Collar.normalized m) (h : SurveyBounds W φ m (2+1) B scope (|m.badRate|+12))
    (hb : 0 < B) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ N in atTop, ∀ (b : MassRay W φ m B N) {c v : ℝ},
      b.verified c → b.verified v → scope (b.courseAt c) → scope (b.courseAt v) →
      b.rows c v a := by
  obtain ⟨J,p,K,hK⟩ := typical h hb
  obtain ⟨d⟩ := h.family
  refine ⟨max 0 (Ladder.price (2*J)),le_max_left _ _,?_⟩
  filter_upwards [hK,m.compressed W φ d.profiles (2*J),m.mixed_eventually,
    eventually_ge_atTop (2:ℝ),eventually_ge_atTop (m.width.B / m.C + 1)] with N hs ht hp hn hu
  intro b c v hc hv hc' hv'
  have hw : m.width.B ≤ m.C * (⌊b.p.i.length⌋₊:ℝ) := by
    rw [mul_comm m.C,← div_le_iff₀ m.size]
    linarith only [hu,b.p.size.length,Nat.lt_floor_add_one b.p.i.length]
  have hc₀ := point_mass b.p.size.length hc.1
  have hv₀ := point_mass b.p.size.length hv.1
  exact m.counted_rows W φ b.p.i b.r b.start.good.2.1.1 (Along.cube b.p)
    norms hs.1 ht b.start.hl hb hn hc₀ hv₀ b.principal (h.origin _ hc') (h.origin _ hv')
    b.fit b.start.good hw (hp b.r (by linarith only [hn])) (le_max_right 0 _)
    (hs.2 b hc' hc.2.1) (hs.2 b hv' hv.2.1)

end MassRay
end Critical.Shield.Method.Vary

