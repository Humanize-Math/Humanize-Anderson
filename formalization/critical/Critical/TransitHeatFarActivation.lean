import Critical.TransitHeatQuietPrior
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarActivationInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
open Charge

theorem alarm_sharp (hp : w ∈ Plate β J A) (hn : 1 ≤ A)
    (ht : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20)
    (hf : ⌊-w.1⌋₊ = ⌊A⌋₊) (hj : j < s.grid.k)
    (hy : s.grid.logPoint (j+1) ≤ y) :
    let a := s.fixedCourse h.pos w.2.1
    Seed.deviation a.i a.x a.τ (a.r.t (j+1)) ≤ Real.exp ((12/5)*y) := by
  intro a
  have hx : |a.x| ≤ 2*β/1000 := by
    change |h.data.i.y*Real.sqrt h.data.G.det/h.data.i.length-1| ≤ _
    rw [data,clock_eq _ _ h.inside,(values h.pos w.2.1 h.inside).2.2,record_length]
    exact hp.2.2.clock
  have hi : a.i.length ≤ 2*A := by
    change (record h.pos w.2.1).i.length ≤ _
    rw [record_length]
    linarith only [hn,(Plate.limits hp s.pos.le).2]
  have he : a.τ = micro (2+1) B a.i := by
    change micro (2+1) B (record s.pos 0).i = micro (2+1) B (record h.pos w.2.1).i
    rw [micro,micro,record_length,record_length,hf]
  have hw : Real.sqrt (a.r.t (j+1)) ≤ Real.exp (-β*A) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,show -β*A + -β*A = -2*β*A by ring]
    exact s.grid.last _ hj
  have hw' := Real.log_le_log (Real.sqrt_pos.mpr (a.r.pos _)) hw
  rw [Real.log_exp] at hw'
  have hh := Seed.location (i := a.i) (a.r.pos (j+1)) (by norm_num : (0:ℝ) ≤ 2+1)
    (s.start 0).hb ht
  rw [one_div,Real.log_inv,← he] at hh
  have h₀ := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 a.i.length_pos.le
  have h₁ := mul_le_mul_of_nonneg_left hi q.beta.le
  have h₂ := mul_pos q.beta a.i.length_pos
  rw [Seed.deviation,Real.exp_le_exp]
  unfold Mesh.logPoint at hy
  rw [min_eq_left hj] at hy
  change Real.log (Real.sqrt (a.r.t (j+1))) ≤ y at hy
  linarith only [hh,hw',hy,h₀,h₁,h₂]

theorem earlier_sharp (hp : w ∈ Plate β J A) (hn : 1 ≤ A)
    (ht : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20)
    (hf : ⌊-w.1⌋₊ = ⌊A⌋₊) (hj : j ≤ s.grid.k)
    (hle : ∀ l < j, s.grid.logPoint (l+1) ≤ y)
    (hv : priorSafe (s.fixedCourse h.pos w.2.1) P j) :
    h.Activation j (Real.exp ((12/5)*y)) := by
  intro l hl i
  let a := s.fixedCourse h.pos w.2.1
  have he : ⌊a.i.length⌋₊ = ⌊A⌋₊ := by
    change ⌊(record h.pos w.2.1).i.length⌋₊ = _
    rw [record_length,hf]
  have hh := (hv l hl).safe i
  change (law P : Measure (Space Ω)).real
    {z | m.alarm s.grid h.symbol ⌊a.i.length⌋₊ l (h.stage l) ((s.grid.tiles l).center i) z}
      ≤ Seed.deviation a.i a.x a.τ (a.r.t (l+1)) at hh
  rw [he] at hh
  have hs := m.alarms W s.grid h.symbol s.rolling_good.2.1.1 h.source l i
  exact (measureReal_mono hs).trans (hh.trans (h.alarm_sharp hp hn ht hf (hl.trans_le hj) (hle _ hl)))


open Alarm.Selection
private def sharpTrust (m : Method q.setup) (P : ProbabilityMeasure Ω) (ρ : Cutoff)
    (x τ : ℝ) (a : RealAxis.HeatSymbol) (b : Sample (Space Ω)) {t : ℝ} (ht : 0 < t) :=
  let w := Real.sqrt t
  let tile := (Seed.cover (Real.sqrt_pos.mpr ht)).some
  ∀ u : Fin tile.n, (law P : Measure (Space Ω)).real
    {ω | ∃ y, dist y (tile.center u) ≤ 2*w ∧
      (m.H-2 ≤ (m.probes w).run b a t (m.C*⌊ρ.length⌋₊*w) ω y ∨
        Screen.rayleigh a (Screen.form (b.A ω)) t (testing (m.width.B*w) y) ≤ 7*(10*q.setup.δ))}
    ≤ Seed.deviation ρ x τ t


private theorem sharp_at {a b : Course (Space Ω) m}
    (hs : Sync a b) (hx : a.x = b.x) {j : ℕ}
    (ht : ∀ l ≤ j+1, a.r.t l = b.r.t l)
    (hu : b.trusted (supply P) j) : a.trusted (supply P) j := by
  change sharpTrust m P a.i a.x a.τ a.a (a.pre j) (a.r.pos (j+1))
  have he := hs.phase j (fun l hl => ht l (hl.trans (Nat.le_succ j)))
  have hb (τ t : ℝ) (hp : 0 < t) (he : τ = b.τ) (ht : t = b.r.t (j+1)) :
      sharpTrust m P b.i b.x τ b.a (b.pre j) hp := by
    subst τ t
    exact hu
  rw [hs.input,hx,hs.symbol,he]
  exact hb _ _ _ hs.start (ht _ le_rfl)

end Room

def ActiveCoreSharp (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) : Prop :=
  ∀ {A : ℝ} (s : Gauge W φ m B A), N ≤ A → ∀ {w : Input} (h : s.Room w)
    (v : Gauge W φ m B (-w.1)), A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
    Trajectory.Body.Safe β (2*J) (-w.1) w.2.1 → ∀ {y : ℝ}, s.Shot y → y ≤ -β*(-w.1) →
    Through (v.sample w.2.1) P y R → h.Activation (s.grid.firstFace y) (Real.exp ((12/5)*y))

theorem active_cores_sharp (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, ActiveCoreSharp W φ m B J R N := by
  obtain ⟨l,hr⟩ := (all_inward W φ m 2 (by norm_num) d hh hb hδ hu hT).exists
  filter_upwards [hr] with R hr
  have hm := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop
    (by norm_num : (0:ℝ) < 2)
  filter_upwards [hm.eventually hr] with J hr
  obtain ⟨U,hU⟩ := eventually_atTop.mp hr
  let V := 1 + Real.log (8*(2+1+B+1))/2
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (20*V/β)]
    with N hN h₁ h₂
  intro A s hn w h v hm hf hs y p hy hc
  let a := v.sample w.2.1
  have ha : a.i.length = -w.1 := v.at_length _
  have hn' := (hN.trans hn).trans hm
  have hu := hU _ hn'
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

  have hv : V ≤ β*A/20 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20),mul_comm V,mul_comm β]
    exact (div_le_iff₀ q.beta).mp (h₂.trans hn)
  have he : -w.1 ≤ (⌊A⌋₊:ℝ)+1 := (Nat.lt_floor_add_one _).le.trans_eq (by rw [hf])
  refine h.earlier_sharp (J := J) ⟨hm,he,hs⟩ (h₁.trans hn) hv hf p.bound ?_ ?_
  · intro j hj
    exact (lt_of_not_ge fun hu => not_le.mpr hj (s.grid.first_le hu)).le
  intro j hj
  exact Room.sharp_at (h.sync_course (v := v) hm hf) rfl
    (fun t h => ht t (h.trans hj)) (hpr _ hj)


theorem late_activation_sharp (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {y : ℝ} (_p : s.Shot y) (h : s.Room w),
      w ∈ Plate β J A → s.BeforeShot w y R → (∀ᶠ u in 𝓝 w, s.Room u) →
      h.LateCells (s.grid.firstFace y) (Real.exp ((12/5)*y)) →
      h.Activation (s.grid.firstFace y) (Real.exp ((12/5)*y)) := by
  have hh₀ := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (active_cores_sharp (W:=W) (φ:=φ) d hh hB hδ hu hT)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hg
  filter_upwards [hh₀,eventually_gt_atTop (0:ℝ)] with R hr hR
  filter_upwards [hr,eventually_gt_atTop (0:ℝ)] with J hJ hj
  filter_upwards [hJ,eventually_ge_atTop M,eventually_gt_atTop (64*(2*J))]
    with A ha h₁ h₃ s w y p h hP hs hW he l hl
  by_cases hh₁ : -β*(-w.1) ≤ s.grid.logPoint (l+1)
  · exact he l hl hh₁
  have h₀ : s.grid.logPoint (l+1) < y := lt_of_not_ge
    fun hu => not_le.mpr hl (s.grid.first_le hu)
  obtain ⟨t,ht,hy⟩ := exists_between (lt_min h₀ (lt_of_not_ge hh₁))
  obtain ⟨hy,hy'⟩ := lt_min_iff.mp hy
  have ht' : s.Shot t :=
    let H := s.grid.first_spec ((s.grid.logPoint_mono (Nat.zero_le _)).trans ht.le)
      (hy.le.trans (p.arc.2.trans (s.grid.log_terminal _)))
    ⟨H.1,H.2⟩
  have h₄ : l < s.grid.firstFace t :=
    lt_of_not_ge fun hl' => not_le.mpr ht (ht'.arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ hl')))
  have h₅ : Through (s.rolling (-w.1) w.2.1) P t R :=
    fun i hi t' h ht => (s.ratio_le w i t' _).mp (hs i hi t' h (ht.trans_lt hy))
  have h₆ : ∀ᶠ u : Input in 𝓝 w, t < -β*(-u.1) :=
    (show ContinuousAt (fun u : Input => -β*(-u.1)) w by fun_prop).eventually
      (lt_mem_nhds hy')
  suffices h.Activation (s.grid.firstFace t) (Real.exp ((12/5)*y)) from this l h₄
  refine h.activation_limit ht'.bound (Real.exp_pos _).le ?_
  refine ((dense_modes hW hj h₃ hR hP h₅).and_eventually h₆).mono ?_
  rintro u ⟨⟨g,hl',hf,hu,hc⟩,hx⟩
  obtain ⟨b⟩ := hM _ (h₁.trans hl')
  have hprior := ha s le_rfl g b hl' hf hu ht' hx.le ((s.through b _ hl' hf hx).mp hc)
  refine ⟨g,fun k hk i => (hprior k hk i).trans (Real.exp_le_exp.mpr ?_)⟩
  linarith only [hy]

end Gauge
end Critical.Shield.Method.Vary
