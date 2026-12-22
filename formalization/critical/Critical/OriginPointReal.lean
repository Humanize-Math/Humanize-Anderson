import Critical.OriginPointColumns
import Critical.OriginFieldRamp

/-! Recover the three mean derivatives from an actual admissible
record and the previous-layer probability bounds. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originPointRealInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent.Origin



namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open TwoLoop TwoLoop.Return TwoLoop.Return.Difference

private theorem point_noise_limit {g Y S L D T E X : ℝ} (hg : 0 < g) (hs : 0 < S)
    (hu : S ≤ 1/100) (hl : 0 ≤ L) (hd : 0 ≤ D) (ht : 0 ≤ T)
    (hx : 1 ≤ (2*g)*X)
    (hf : |(2*g)*Y| ≤ S*g + (4*S*D*L^2+2*S*T*L + E))
    (hc : (16*S*D*L^2+8*S*T*L + E)*X ≤ 1/50) : |Y| ≤ 1/20 := by
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*g)] at hf
  have he : (16*S*D*L^2+8*S*T*L + E) ≤ 2*g*(1/50) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < X from pos_of_mul_pos_right
      (zero_lt_one.trans_le hx) (by positivity))
    nlinarith only [hc,hx]
  have hi := mul_le_mul_of_nonneg_right hu hg.le
  apply le_of_mul_le_mul_left _ (show 0 < 2*g by positivity)
  linarith only [hf,he,hi,hg,show 0 ≤ S*D*L^2 by positivity,show 0 ≤ S*T*L by positivity]

def FirstMass (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J N : ℝ)
    (hu : β ≤ 1/100000000) : Prop :=
  ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (p : Fit N A θ), w ∈ Plate β J A → w.2.1.2.1^2*N ≤ 64 →
    let j := s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0))
    let h := hw.self_of_nhds
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ 1/100 →
    ∀ e : Bounds, let T := s.measurements p hu hw e
                  |T.m 0 (0,1,0,0)+1| ≤ 1/20 ∧
                  |T.m 0 (0,0,w.2.1.2.1,0)| ≤ 1/20 ∧
                  ∀ u, |T.m 0 (0,0,0,u)| ≤ 1/20*‖u‖

theorem first_mass (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, FirstMass W φ m B J N hu := by
  filter_upwards [Room.bill_budget W φ m B q.beta,Room.lift_small W φ q B J q.beta,
    Room.noise_small W φ m B J q.beta,Room.matrix_small W φ m B J q.beta,
    Shot.small_radii φ,eventually_ge_atTop (10000:ℝ)] with N hB hL hN hM hS h₀
  intro A θ s w hw p hp hq j h ha hv e T
  let σ := Tangent.Radii.radius N A θ 0
  let t := Real.log σ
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
  have hσ := (s.grid.onArc hj.le r.arc).before.trans_eq ht
  have hR := (Real.exp_pos (-β*A)).le
  have hf := h.response_shifts hj r.arc hR ha hi' 0 Shot.low_zero
  have hc := hf.1.zero.pos
  have hd := hf.2.zero.pos
  change 0 ≤ h.liftCost j (Real.exp (-β*A)) a.S at hc
  change 0 ≤ h.fieldCost j (Real.exp (-β*A)) a.S at hd
  rw [ht] at hc hd
  refine ⟨?_,?_,?_⟩
  · have hs' := r.scalar_point h hw hj hR ha hi' hs hl hm ht
    have hu' := hL h hp p hq j hj.le
    have ht' := hB h p j hj hσ ha
    let L := h.liftCost j (Real.exp (-β*A)) (σ^2)
    have hh : L*(2+L) ≤ 1/400 := by
      have hh' : 4*(L*(2+L)) ≤ 1/100 := by
        refine (le_of_eq ?_).trans hu'
        change _ = 1/σ^2 * (4*σ^2*L*(2+L))
        field_simp
        ring
      linarith only [hh']
    have hv' : (ν₀).real (h.safe j)ᶜ ≤ 1/100 := hv
    have hn : 0 ≤ (ν₀).real (h.safe j)ᶜ := measureReal_nonneg
    rw [measureReal_compl (h.safe_meas hj.le)] at hn hv'
    simp only [Measure.real,measure_univ,ENNReal.toReal_one] at hn hv'
    unfold T
    rw [s.measure_mass p hu hw e (Nat.zero_le _)]
    change |σ^2*r.spectrum h hw σ (0,1,0,0) 0 + 1| ≤ _
    change |σ^2*r.spectrum h hw σ (0,1,0,0) 0 + (ν₀).real (h.safe j)| ≤ L*(2+L)+_ at hs'
    rw [abs_le] at hs' ⊢
    unfold Measure.real at hs'
    constructor <;> linarith only [hs',hh,ht',hn,hv']
  · have hg : 0 < w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1 ▸ h.data.g_positive
    have hh := r.noise_point h hw hj hR ha hi' hg hs hl hm ht
    have hx : (2*w.2.1.2.1) • ((0,0,w.2.1.2.1,0) : Velocity MatrixData) =
        (0,0,2*w.2.1.2.1^2,0) := by
      simp [Prod.smul_mk]
      ring
    have he : σ^2 ≤ 1/100 := by
      have hx' := Real.exp_le_exp.mpr (first_early p)
      change Real.exp (Real.log σ) ≤ _ at hx'
      rw [Real.exp_log hs,neg_div,Real.exp_neg,← one_div] at hx'
      refine (pow_le_of_le_one hs.le hl (by decide : (2:ℕ) ≠ 0)).trans
        (hx'.trans (one_div_le_one_div_of_le (by norm_num) ?_))
      linarith only [h₀,p.low,Real.add_one_le_exp (A/100)]
    have hb := (s.start 0).hb
    refine point_noise_limit hg (sq_pos_of_pos hs) he hc (show 0 ≤ B/h.data.i.ε^2 by positivity)
      h.startCost_nn (inverse_strength hp p hg)
      ?_ (hN h hp p hq j hj hσ ha)
    unfold T
    rw [← smul_eq_mul,← map_smul,hx,s.measure_mass p hu hw e (Nat.zero_le _)]
    exact hh
  · intro u
    unfold T
    rw [s.measure_mass p hu hw e (Nat.zero_le _)]
    refine (r.matrix_point h hw hj hR ha hi' hs hl hm ht u).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
    have hh := hM h hp p hq j hj hσ ha
    have hx : σ^2 ≤ 1 := pow_le_one₀ hs.le hl
    have hf' := mul_le_of_le_one_left hc hx
    have hv' := mul_nonneg (mul_nonneg (sq_nonneg σ) hd) hc
    linarith only [hh,hf',hv',hc]

end Gauge
end Critical.Shield.Method.Vary
