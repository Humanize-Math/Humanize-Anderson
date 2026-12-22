import PaperAlignment.InitialColumns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance initialControlInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000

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

open Tangent.Origin



namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open TwoLoop TwoLoop.Return TwoLoop.Return.Difference

open TwoLoop.Physical
local notation "I" => Grid 4

namespace Room

theorem bill_small_at {δ : ℝ} (hδ : 0 < δ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), Fit N A θ → ∀ j < s.grid.k,
    s.grid.t j ≤ Tangent.Radii.radius N A θ 0 ^ 2 →
    h.Activation j (Real.exp (-b*A)) →
    (∫ z, h.totalBill (Tangent.Radii.radius N A θ 0) j z ∂ν₀) ≤ δ := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (2+amplification m)
    (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2+d:ℕ):ℝ) b hb).const_mul
    (maskPrice m * startFactor B^(2+d))
  rw [mul_zero] at he
  obtain ⟨U,hU⟩ := eventually_atTop.1 (he.eventually (ge_mem_nhds hδ))
  filter_upwards [eventually_ge_atTop U] with N hn
  intro A θ s w h p j hj ht ha
  have hh := hU A (hn.trans p.low)
  rw [Real.rpow_natCast] at hh
  let σ := Tangent.Radii.radius N A θ 0
  have hσ : 0 ≤ σ^2/s.startTime := div_nonneg (sq_nonneg _) s.startTime_pos.le
  have hp := maskPrice_nonneg m
  have hm := amplification_nonneg m
  have h₀ := q.setup.ratio
  have ht' : (1+q.setup.g)^j ≤ σ^2 / s.startTime := by
    rw [le_div_iff₀ s.startTime_pos,mul_comm,← power_prefix s hj]
    exact ht
  have hg : (2+amplification m)^j ≤ (σ^2 / s.startTime)^d := by
    refine (pow_le_pow_left₀ (by positivity) hd.le j).trans ?_
    rw [← pow_mul,mul_comm d j,pow_mul]
    exact pow_le_pow_left₀ (by positivity) ht' d
  refine (h.totalBill_bound hj.le ha (Real.exp_pos _).le σ).trans ?_
  calc
    _ ≤ maskPrice m * (σ^2/s.startTime)^2 * Real.exp (-b*A) * (σ^2/s.startTime)^d :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = maskPrice m * (σ^2/s.startTime)^(2+d) * Real.exp (-b*A) := by rw [pow_add]; ring
    _ ≤ maskPrice m * (startFactor B*A)^(2+d) * Real.exp (-b*A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hσ (radius_ratio s p) _) hp) (Real.exp_pos _).le
    _ ≤ δ := by rw [mul_pow]; exact le_trans (le_of_eq (by ring)) hh


end Room

theorem mass_column_at {δ : ℝ} (hδ : 0 < δ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ),
    w ∈ Plate β J A → w.2.1.2.1^2*N ≤ 64 →
    hw.self_of_nhds.Activation (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
      (Real.exp (-b*A)) →
    ∀ e : Bounds, ‖(s.measurements p hu hw e).z 0 (0,1,0,0)‖ ≤ δ := by
  filter_upwards [Room.bill_small_at (half_pos hδ) W φ m B hb,Room.lift_at (half_pos hδ) W φ q B J hb,
    Shot.small_radii φ] with N hB hL hS
  intro A θ s w hw p hp hq ha e
  let h := hw.self_of_nhds
  let σ := Tangent.Radii.radius N A θ 0
  let t := Real.log σ
  let j := s.grid.firstFace t
  let r : s.Shot t := s.scheduled p hu (Nat.zero_le _)
  let a := h.contact r.bound r.arc
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have ht : a.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hj : j < s.grid.k := Shot.initial_index p hu s
  obtain ⟨hl,hm,hi⟩ := hS p
  have hi' : h.data.i.ε*φ.radius < 1/2 := by
    have hl := (Plate.limits hp ((zero_lt_one.trans p.positive).le.trans p.low)).1
    rw [Room.data,record_scale]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hl))
      φ.radius_nonneg).trans_lt hi
  have hc := hB h p j hj ((s.grid.onArc hj.le r.arc).before.trans_eq ht) ha
  have hd := hL h hp p hq j hj.le
  rw [s.measure_matrix p hu hw e (Nat.zero_le _)]
  refine project_small fun k hk => ?_
  have h₀ := r.scalar_bound h hw σ hj (Real.exp_pos _).le ha hi' k hk
    (h.totalBill_int σ j) (h.totalBill_nn σ j)
    (r.bill_estimate h hw hj hs hl hm ht k hk)
  refine h₀.trans ?_
  dsimp only
  rw [ht]
  exact (add_le_add hd hc).trans_eq (by ring)


theorem noise_column_at {δ : ℝ} (hδ : 0 < δ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ),
    w ∈ Plate β J A → w.2.1.2.1^2*N ≤ 64 →
    hw.self_of_nhds.Activation (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
      (Real.exp (-b*A)) →
    ∀ e : Bounds, ‖(s.measurements p hu hw e).z 0 (0,0,w.2.1.2.1,0)‖ ≤ δ := by
  filter_upwards [Room.noise_at hδ W φ m B J hb,
    Shot.small_radii φ] with N hL hS
  intro A θ s w hw p hp hq ha e
  let h := hw.self_of_nhds
  let σ := Tangent.Radii.radius N A θ 0
  let t := Real.log σ
  let j := s.grid.firstFace t
  let r : s.Shot t := s.scheduled p hu (Nat.zero_le _)
  let a := h.contact r.bound r.arc
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have ht : a.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hj : j < s.grid.k := Shot.initial_index p hu s
  obtain ⟨hl,hm,hi⟩ := hS p
  have hi' : h.data.i.ε*φ.radius < 1/2 := by
    have hl := (Plate.limits hp ((zero_lt_one.trans p.positive).le.trans p.low)).1
    rw [Room.data,record_scale]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hl))
      φ.radius_nonneg).trans_lt hi
  have hd := hL h hp p hq j hj ((s.grid.onArc hj.le r.arc).before.trans_eq ht) ha
  have hg : 0 < w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1 ▸ h.data.g_positive
  let T := s.measurements p hu hw e
  have hc : ‖T.z 0 (0,0,2*w.2.1.2.1^2,0)‖ * root N ^ 50 ≤ δ := by
    unfold T
    rw [s.measure_matrix p hu hw e (Nat.zero_le _)]
    refine le_trans (mul_le_mul_of_nonneg_right (project_small ?_)
      (pow_nonneg (Real.rpow_nonneg (zero_lt_one.trans p.positive).le _) _)) hd
    exact fun k hk => r.noise_bound h hw hj (Real.exp_pos _).le ha hi' hg hs hl hm ht k hk
  have hx : (2*w.2.1.2.1) • ((0,0,w.2.1.2.1,0) : Velocity MatrixData) =
      (0,0,2*w.2.1.2.1^2,0) := by
    simp [Prod.smul_mk]
    ring
  rw [← hx,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_comm
    (2*w.2.1.2.1),mul_assoc] at hc
  exact (le_mul_of_one_le_right (norm_nonneg _) (inverse_strength hp p hg)).trans hc


theorem matrix_column_at {δ : ℝ} (hδ : 0 < δ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ),
    w ∈ Plate β J A → w.2.1.2.1^2*N ≤ 64 →
    hw.self_of_nhds.Activation (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
      (Real.exp (-b*A)) →
    (ν₀).real (hw.self_of_nhds.safe (s.grid.firstFace
      (Real.log (Tangent.Radii.radius N A θ 0))))ᶜ ≤ (δ/2) →
    ∀ (e : Bounds) (u : MatrixData), ‖(s.measurements p hu hw e).z 0 (0,0,0,u) - u‖ ≤
      δ*‖u‖ := by
  filter_upwards [Room.matrix_at (half_pos hδ) W φ m B J hb,
    Shot.small_radii φ] with N hL hS
  intro A θ s w hw p hp hq ha hv e u
  let h := hw.self_of_nhds
  let σ := Tangent.Radii.radius N A θ 0
  let t := Real.log σ
  let j := s.grid.firstFace t
  let r : s.Shot t := s.scheduled p hu (Nat.zero_le _)
  let a := h.contact r.bound r.arc
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have ht : a.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hj : j < s.grid.k := Shot.initial_index p hu s
  obtain ⟨hl,hm,hi⟩ := hS p
  have hi' : h.data.i.ε*φ.radius < 1/2 := by
    have hl := (Plate.limits hp ((zero_lt_one.trans p.positive).le.trans p.low)).1
    rw [Room.data,record_scale]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hl))
      φ.radius_nonneg).trans_lt hi
  have hd := hL h hp p hq j hj ((s.grid.onArc hj.le r.arc).before.trans_eq ht) ha
  let G := r.spectrum h hw σ (0,0,0,u)
  let c := (ν₀).real (h.safe j)
  have hc : ‖Match.project (G-c • bowl (tensor u))‖ ≤ (δ/2)*‖u‖ := by
    refine project_small fun k hk => ?_
    have h₀ := r.matrix_bound h hw hj (Real.exp_pos _).le ha hi' hs hl hm ht u k hk
    refine h₀.trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hd (norm_nonneg u))
    ring
  rw [map_sub,map_smul,exact_quadratic] at hc
  have he : |c-1| ≤ (δ/2) := by
    have hh : (ν₀).real (h.safe j)ᶜ ≤ (δ/2) := hv
    have hn : 0 ≤ (ν₀).real (h.safe j)ᶜ := measureReal_nonneg
    rw [measureReal_compl (h.safe_meas hj.le)] at hn hh
    simp only [Measure.real,measure_univ,ENNReal.toReal_one] at hn hh
    unfold c Measure.real
    rw [abs_sub_comm,abs_of_nonneg hn]
    exact hh
  have hl' : ‖c • u-u‖ ≤ (δ/2)*‖u‖ := by
    rw [show c • u-u=(c-1) • u by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg u)
  rw [s.measure_matrix p hu hw e (Nat.zero_le _)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (c • u) _).trans
    ((add_le_add hc hl').trans_eq (by ring))


end Gauge
end Critical.Shield.Method.Vary
