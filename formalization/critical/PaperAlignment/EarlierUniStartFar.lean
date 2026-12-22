import PaperAlignment.PowerLensPrepared
import PaperAlignment.EarlierFaceFloor

/-! Initial branch in the exact trial norm. This keeps the bare multiplication term
weighted by its microscopic time, uniformly up to the end of the short range. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierUniStartFarInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)




open Shot Rings
local notation "r" => Real.exp y
local notation "j₀" => s.grid.firstFace y
local notation "H₀" => UnitTorusL2
local notation "a₀" => d.point e
variable {τ u H : ℝ} {hτ : 0 < τ}

theorem uni_start_far_bound (a : ShortPulseInitial q hτ) (hs : Alarm.Thermal.Slender y)
    (hj : (j₀) < s.grid.k) (hS : (a₀).S ≤ A^i*s.startTime) (hL : q.setup.potential*A^i ≤ L)
    (hc : a.C ≤ L) (hL' : 1 ≤ L) (h₁ : 20000000 ≤ u) (h₂ : a.C ≤ u)
    (p : PT) (hd : u*r ≤ dist p.1 p.2)
    (X : TangentV) (hH : 0 < H) (hX : TrialBudget s w (r₀) X H)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hp : RateProbes s K)
    (hr : (1+allGain m K)^(j₀) ≤ A^j)
    (hn : 0 < n) (hy : Bound ν₀ n (h₀).width (A^5/s.startTime)) :
    let P₀ := 12*L^2
    let E := Real.exp (-(a.γ*u))
    Bound ((ν₀).restrict ((h₀).safe (j₀))) n
      (d.shortRowEntry hτ (Nat.zero_le (endIndex)) X e.bound e.arc p)
      (earlierStartPrice A P₀ E H i j) := by
  intro P₀ E
  let V := forward (r₀) w.2.1.2.1 X
  let T := (h₀).jet V s.surface (j₀)
  let D := A^(i+j)*s.startTime
  let b := 80*H*((24*ringGain^2+2)*P₀^2*Real.sqrt E)
  let c := 12*P₀*E*D*H
  have ha := s.pos
  have ht := s.startTime_pos
  have hb : 0 ≤ b := by unfold b; positivity
  have hc' : 0 ≤ c := by unfold c P₀ D E; positivity
  have he := (Bound.constant (le_of_eq (Real.norm_of_nonneg hb))).add (hy.norm.scale c) hn.ne'
  rw [Real.norm_of_nonneg hc'] at he
  have hi := Nat.zero_le (endIndex)
  refine ((he.mono_measure Measure.restrict_le_self).major
    ((d.shortRow_measured hτ hi X e.bound e.arc p).mono_measure Measure.restrict_le_self) ?_).mono ?_
  · filter_upwards [ae_restrict_mem ((h₀).safe_meas e.bound),
      (h₀).tangentJet_eq d.room e.bound V,
      ae_restrict_of_ae ((h₀).reach_jet d.room V hj)] with z hz hv hr'
    rw [shortRowEntry,d.runningRow_block]
    change ‖Reading.shortReport (a₀).positive hτ (d.pointRow e hi X z) p‖ ≤ ‖b+c • ‖(h₀).width z‖‖
    rw [d.point_eq,pointForce,d.U_first,Pi.zero_apply,sub_zero]
    change ‖Reading.shortReport (a₀).positive hτ (Shot.sandwich (a₀) z V.2.1 ((h₀).tangentJet (j₀) z V)) p‖ ≤ _
    rw [hv,smul_eq_mul,Real.norm_of_nonneg (by positivity)]
    have hV : shortSize s V ≤ 4*H := hX.short
    have hV' : ‖kinetic V.2.1‖ ≤ 4*H := (le_add_of_nonneg_left (by positivity)).trans hV
    have hT : (a₀).S*‖T z‖ ≤ A^i*s.startTime*(A^j*(4*H)*‖(h₀).width z‖) :=
      mul_le_mul hS ((early_vector (h₀) e.bound hg hp z V).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hr hV (shortSize_nn s V) (by positivity))
          (norm_nonneg _))) (norm_nonneg _) (by positivity)
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have hP : 0 ≤ P₀ := by unfold P₀; positivity
    refine (d.lens_start_far e a hs hj hS hL hc hL' h₁ h₂ p hd V.2.1 (T z) z hH
      (hr' hz)).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith only [hV']) (by positivity)
    exact (mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 3*P₀*E)).trans_eq (by
      unfold c D; rw [pow_add];ring)
  unfold earlierStartPrice b c D
  rw [pow_add _ (i+j)]
  exact le_of_eq (by field_simp;ring)

theorem uni_start_near_bound (hsτ : τ ≤ 1)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hp : RateProbes s K)
    (hu : (a₀).S ≤ 1) (hS : (a₀).S ≤ A^i*s.startTime) (hr : (1+allGain m K)^(j₀) ≤ A^j)
    (X : TangentV) (hX : TrialBudget s w (r₀) X H) (p : PT)
    (hn : 0 < n) (hy : Bound ν₀ n (h₀).width (A^5/s.startTime)) :
    Bound ((ν₀).restrict ((h₀).safe (j₀))) n
      (d.shortRowEntry hτ (Nat.zero_le (endIndex)) X e.bound e.arc p)
      (4*shortProbeConstant τ*H*bareCost q A i j) := by
  have hc := (show 0 ≤ shortProbeConstant τ from sq_nonneg _)
  have hH := hX.nn
  have hm := d.start_moment hn hy i j
  have hf := hm.norm.scale (4*shortProbeConstant τ*H)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 4*shortProbeConstant τ*H)] at hf
  refine (hf.mono_measure Measure.restrict_le_self).major
    ((d.shortRow_measured hτ (Nat.zero_le (endIndex)) X e.bound e.arc p).mono_measure Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem ((h₀).safe_meas e.bound),
    ae_restrict_of_ae (d.short_bare_entries (hτ:=hτ) e hsτ hg hp hu hS hr X)] with z hz hv
  rw [shortRowEntry,d.runningRow_block,smul_eq_mul,Real.norm_of_nonneg (by positivity)]
  let V := forward (r₀) w.2.1.2.1 X
  have hV : shortSize s V ≤ 4*H := hX.short
  refine (hv hz p).trans ((mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self _)
    hV (shortSize_nn s V) (abs_nonneg _)) hc).trans_eq ?_)
  simp only [Real.norm_eq_abs]
  ring

theorem uni_start_bound (hsτ : τ ≤ 1) (a : ShortPulseInitial q hτ) (hs : Alarm.Thermal.Slender y)
    (hj : (j₀) < s.grid.k) (hS : (a₀).S ≤ A^i*s.startTime)
    (p : PT) (hu : 0 ≤ u) (hd : u*r ≤ dist p.1 p.2)
    (X : TangentV) (hX : TrialBudget s w (r₀) X H)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hp : RateProbes s K)
    (hr : (1+allGain m K)^(j₀) ≤ A^j)
    (hn : 0 < n) (hy : Bound ν₀ n (h₀).width (A^5/s.startTime)) :
    Bound ((ν₀).restrict ((h₀).safe (j₀))) n
      (d.shortRowEntry hτ (Nat.zero_le (endIndex)) X e.bound e.arc p)
      (lensStartCost a A i j*lensStartFactor a u*H) := by
  have ha := s.pos
  have hb := q.setup.bound
  have h₁ : (a₀).S ≤ 1 := by rw [d.point_time]; exact pow_le_one₀ (Real.exp_pos _).le hs.1
  have hx := d.uni_start_near_bound (hτ:=hτ) e hsτ hg hp h₁ hS hr X hX p hn hy
  rcases (hX.nn).eq_or_lt with hH | hH
  · rw [←hH] at hx ⊢
    simpa only [mul_zero,zero_mul] using hx
  rcases le_total u (max 20000000 a.C) with h | h
  · exact hx.mono (lens_start_cost_small ha a h hH.le i j)
  let L₀ := lensStartL a A i
  have hl : q.setup.potential*A^i ≤ L₀ := le_add_of_nonneg_left (by positivity)
  have hc : a.C ≤ L₀ := by
    unfold L₀ lensStartL
    linarith only [le_abs_self a.C, show 0 ≤ q.setup.potential*A^i by positivity]
  have hl' : 1 ≤ L₀ := by
    unfold L₀ lensStartL
    linarith only [abs_nonneg a.C, show 0 ≤ q.setup.potential*A^i by positivity]
  exact (d.uni_start_far_bound e a hs hj hS hl hc hl' (max_le_iff.mp h).1 (max_le_iff.mp h).2
    p hd X hH hX hg hp hr hn hy).mono (lens_start_cost_large ha a hu hH.le i j)

theorem uni_start_prepared (hsτ : τ ≤ 1) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (a : ShortPulseInitial q hτ) :
    ∃ r' : ℕ, ∀ n : ℕ, 0 < n → ∀ᶠ N in atTop, ∀ {A θ M J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
      ∀ p : ℕ, ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ) (e : s.Shot y),
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        Real.exp y ≤ (⌊A⌋₊:ℝ)^p * Tangent.Radii.radius N A θ 0 →
        ∀ (X : TangentV) {H : ℝ},
        TrialBudget s w (Tangent.Radii.radius N A θ 0) X H →
        ∀ (v : PT) {u : ℝ}, 0 ≤ u → u*Real.exp y ≤ dist v.1 v.2 →
        Bound ((ν₀).restrict (d.room.self_of_nhds.safe (s.grid.firstFace y))) n
          (d.shortRowEntry hτ (Nat.zero_le (Tangent.Radii.count N A θ)) X e.bound e.arc v)
          (lensStartCost a A (p*2+4) ((p*2+4)*r')*lensStartFactor a u*H) := by
  obtain ⟨b,K,hb,hp⟩ := hp
  obtain ⟨r',hr⟩ := grow_plate (W:=W) (φ:=φ) q m K
  refine ⟨r',?_⟩
  intro n hn
  obtain ⟨T,ht⟩ := eventually_atTop.1 ((Method.meshes hp q.setup).and (Room.width_moment hn W φ m hB))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (200*Real.pi),
    eventually_ge_atTop (8*(2+1+B+1)*Real.exp 2)] with N hT hπ hA A θ M J s w d hlen hx
  obtain ⟨hm,hw⟩ := ht A (hT.trans d.fit.low)
  have hg : ‖w.2.1.2.1‖ ≤ 1 := by
    have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg]
    have hh : w.2.1.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  have hp : RateProbes s K := by
    intro i hi y k
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hm s.grid i hi y k)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  have hy := hw d.room.self_of_nhds d.room ((half_le_self s.pos.le).trans_eq hlen.symm)
  intro p k hk y e hl hu hs X H hX v u h₀' hd
  obtain ⟨hj,hS,ht'⟩ := d.short_window hk (hA.trans d.fit.low) hl hu hs
  rw [←d.point_time e] at hS
  have hh := ((Real.le_log_iff_exp_le (d.fit.pos hk)).mpr hu).trans (d.radius_upper hk)
  have hsmall : Alarm.Thermal.Slender y := by
    refine ⟨Real.exp_le_one_iff.mpr (by linarith only [hh,s.pos]),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos y),one_div,←Real.exp_neg]
    linarith only [hπ.trans d.fit.low,hh,Real.add_one_le_exp (-y)]
  exact d.uni_start_bound e hsτ a hsmall hj hS v h₀' hd X hX hg hp (hr hj ht') hn hy


end Board
end Gauge
end Critical.Shield.Method.Vary
end