import Critical.ScoreExclusion
import Critical.OriginFieldRamp

/-! The finite observation estimate is used only while the trajectory
stays under its cap, up to and excluding the measurement face. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartExclusionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open Alarm.Selection

def GuardedCore (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N Y : ℝ) : Prop :=
  ∀ {A : ℝ} (s : Gauge W φ m B A), N ≤ A → ∀ {w : Input} (h : s.Room w)
    (v : Gauge W φ m B (-w.1)), A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
    Trajectory.Body.Safe β J (-w.1) w.2.1 → ∀ {y : ℝ}, s.Shot y → y ≤ -β*(-w.1) →
    Through (v.sample w.2.1) P y R → h.Exclusion (s.grid.firstFace y) Y

theorem guarded_cores {Y : ℝ} (hY : 0 ≤ Y) (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hp : Screens W φ m 2 B (Y + 13)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, GuardedCore W φ m B J R N Y := by
  obtain ⟨l,hl,hr⟩ := ((uniform_closed W φ m 2 (by norm_num) d hb hT).and
    (all_inward W φ m 2 (by norm_num) d hh hb hδ hu hT)).exists
  filter_upwards [hr] with R hr
  filter_upwards [hr] with J hr
  obtain ⟨e,he,_⟩ := hl J
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hr.and (hp J (rateAt l) e he))
  filter_upwards [eventually_ge_atTop U] with N hN
  intro A s hn w h v hm hf hs y p hy hc
  let a := v.sample w.2.1
  have ha : a.i.length = -w.1 := v.at_length _
  have hn' := (hN.trans hn).trans hm
  obtain ⟨hu,hp'⟩ := hU _ hn'
  have hw := hu a ha (v.valid hs)
  have heq : s.startTime = a.τ := (h.sync_course (v := v) hm hf).start
  have hy' : y ≤ a.r.logPoint a.r.k := by rw [final_radius]; exact hy
  obtain ⟨hk,ht⟩ := s.grid.first_match a.r heq
    ((s.grid.logPoint_mono (Nat.zero_le _)).trans p.arc.1)
    (p.arc.2.trans (s.grid.log_terminal _)) hy'
  have h₀ : a.r.logPoint 0 ≤ y := (s.start_order v hm).trans
    ((s.grid.logPoint_mono (Nat.zero_le _)).trans p.arc.1)
  have hx : Face a y (s.grid.firstFace y) := by
    rw [hk]
    exact ⟨(a.r.first_spec h₀ hy').1,(a.r.first_spec h₀ hy').2⟩
  have hcap := (hc.near (by linarith only [hw.large]) hw.gap hx).1
  have hpr := hw.reliable.2 _ hx.bound hcap
  intro j hj i
  have ho : ObservedRecord W φ q m 2 B J (rateAt l) a j :=
    ⟨v.valid hs,fun l hl => hpr _ (hl.trans hj),fun l hl => hcap l (hl.trans_le hj)⟩
  obtain ⟨r,h₁,h₂,hr⟩ := h.included (v := v) hm hf (fun t h => ht t (h.trans hj))
    (hj.trans_le hx.bound) ho i
  change r.p = a at h₁
  have hv : r.p.i.length = -w.1 := by rw [h₁,ha]
  refine (measureReal_mono hr).trans ((hp' r hv.ge (by rwa [h₁,h₂])).trans ?_)
  rw [hv,neg_mul]
  have hpos : 0 ≤ Y + 13 := by linarith only [hY]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hm hpos))


/-- The probability exponent can be fixed independently of the size of
the original derivative bound. Every observation up to the final early
time uses the same event. -/
theorem arbitrary_safe {Y : ℝ} (hY : 0 ≤ Y) (d : Family m) (hh : 103 < m.H)
    (hb : 0 < B) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hclip : Alarm.OffBall.Clipping W φ (Y+2) (B/2))
    (hp : Screens W φ m 2 B (Y+13)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}
      (hw : ∀ᶠ u in 𝓝 w, s.Room u),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) R →
        ∀ {t : ℝ} (_ : s.Shot t), t ≤ -A/100 →
          (ν₀).real (hw.self_of_nhds.safe (s.grid.firstFace t))ᶜ ≤ Real.exp (-(Y+2)*A) := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (guarded_cores hY d hh hb hδ hu hT hp),eventually_gt_atTop 0]
    with R hc hr
  filter_upwards [ht.eventually hc,eventually_gt_atTop 0] with J hc hj
  obtain ⟨G,hG⟩ := eventually_atTop.mp hg
  obtain ⟨T,hT'⟩ := hclip
  filter_upwards [hc,eventually_gt_atTop (64*(2*J)),eventually_ge_atTop G,
    eventually_ge_atTop |q.setup.loss.K|,eventually_ge_atTop T,eventually_ge_atTop (1:ℝ)]
    with A ha hn hG' hA hT'₀ h₁ s w hw hw' hy t p ht
  let h := hw.self_of_nhds
  refine h.safe_price (D:=Y) p.bound hA ?_ (h.exclusion_limit p.bound ?_)
  · have hl : A ≤ h.data.i.length := hw'.1.trans (record_length h.pos w.2.1).ge
    have hc' := hT' _ (hT'₀.trans hl) h.data.size.strength
    refine hc'.trans (Real.exp_le_exp.mpr ?_)
    rw [show Y+2+1 = Y+3 by ring]
    exact mul_le_mul_of_nonpos_left hl (by linarith only [hY])
  refine (dense_modes hw hj hn hr hw' hy).mono ?_
  rintro u ⟨hu',hl,hf,hs,hc'⟩
  obtain ⟨g⟩ := hG _ (hG'.trans hl)
  have hy' : t < -β*(-u.1) := by
    have hl' : -u.1 ≤ A+1 := by
      have hh' := Nat.lt_floor_add_one (-u.1)
      rw [hf] at hh'
      exact hh'.le.trans (add_le_add (Nat.floor_le s.pos.le) le_rfl)
    linarith only [mul_le_mul_of_nonneg_left hl' q.beta.le,
      mul_le_mul_of_nonneg_right hu s.pos.le,hu,h₁,ht]
  have hq : Through (g.sample u.2.1) P t (2*R) := by
    apply (s.through g _ hl hf hy').mp
    exact fun i hi z hz hd => hc' i hi z hz (hd.trans ht)
  exact ⟨hu',ha s le_rfl hu' g hl hf hs p hy'.le hq⟩

end Gauge
end Critical.Shield.Method.Vary
