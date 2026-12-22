import PaperAlignment.EarlierTrialMotion

/-! Initial one- and two-sample estimates. The bare term uses only shortSize and all inserted terms use the scaled motion window. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialStart0Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
variable {u H : ℝ} {a : PulseInitial q}

theorem trial_earlier_start_far_bound (a : PulseInitial q) (hs : Alarm.Thermal.Slender y)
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
      (d.rowEntry (Nat.zero_le (endIndex)) X e.bound e.arc p)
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
    (d.rowEntry_measured hi X e.bound e.arc p) ?_).mono ?_
  · filter_upwards [ae_restrict_mem ((h₀).safe_meas e.bound),
      (h₀).tangentJet_eq d.room e.bound V,
      ae_restrict_of_ae ((h₀).reach_jet d.room V hj)] with z hz hv hr'
    rw [rowEntry,d.runningRow_block]
    change ‖Reading.report (a₀).positive (d.pointRow e hi X z) p‖ ≤ ‖b+c • ‖(h₀).width z‖‖
    rw [d.point_eq,pointForce,d.U_first,Pi.zero_apply,sub_zero]
    change ‖Reading.report (a₀).positive (Shot.sandwich (a₀) z V.2.1 ((h₀).tangentJet (j₀) z V)) p‖ ≤ _
    rw [hv,smul_eq_mul,Real.norm_of_nonneg (by positivity)]
    have hV : shortSize s V ≤ 4*H := hX.short
    have hV' : ‖kinetic V.2.1‖ ≤ 4*H := (le_add_of_nonneg_left (by positivity)).trans hV
    have hT : (a₀).S*‖T z‖ ≤ A^i*s.startTime*(A^j*(4*H)*‖(h₀).width z‖) :=
      mul_le_mul hS ((early_vector (h₀) e.bound hg hp z V).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hr hV (shortSize_nn s V) (by positivity))
          (norm_nonneg _))) (norm_nonneg _) (by positivity)
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have hP : 0 ≤ P₀ := by unfold P₀; positivity
    refine (d.earlier_start_far e a hs hj hS hL hc hL' h₁ h₂ p hd V.2.1 (T z) z hH
      (hr' hz)).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith only [hV']) (by positivity)
    exact (mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 3*P₀*E)).trans_eq (by
      unfold c D; rw [pow_add];ring)
  unfold earlierStartPrice b c D
  rw [pow_add _ (i+j)]
  exact le_of_eq (by field_simp;ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialStart1Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
variable {u H : ℝ} {a : PulseInitial q}

theorem trial_earlier_start_near_bound
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hp : RateProbes s K)
    (hu : (a₀).S ≤ 1) (hS : (a₀).S ≤ A^i*s.startTime) (hr : (1+allGain m K)^(j₀) ≤ A^j)
    (X : TangentV) (hX : TrialBudget s w (r₀) X H) (p : PT)
    (hn : 0 < n) (hy : Bound ν₀ n (h₀).width (A^5/s.startTime)) :
    Bound ((ν₀).restrict ((h₀).safe (j₀))) n
      (d.rowEntry (Nat.zero_le (endIndex)) X e.bound e.arc p)
      (4*Reading.report_bound.choose*H*bareCost q A i j) := by
  have hc := Reading.report_bound.choose_spec.1
  have hH := hX.nn
  have hm := d.start_moment hn hy i j
  have hf := hm.norm.scale (4*Reading.report_bound.choose*H)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 4*Reading.report_bound.choose*H)] at hf
  refine (hf.mono_measure Measure.restrict_le_self).major
    (d.rowEntry_measured (Nat.zero_le (endIndex)) X e.bound e.arc p) ?_
  filter_upwards [ae_restrict_mem ((h₀).safe_meas e.bound),
    ae_restrict_of_ae (d.bare_entries e hg hp hu hS hr X)] with z hz hv
  rw [rowEntry,d.runningRow_block,smul_eq_mul,Real.norm_of_nonneg (by positivity)]
  let V := forward (r₀) w.2.1.2.1 X
  have hV : shortSize s V ≤ 4*H := hX.short
  refine (hv hz p).trans ((mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self _)
    hV (shortSize_nn s V) (abs_nonneg _)) hc).trans_eq ?_)
  simp only [Real.norm_eq_abs]
  ring

theorem trial_earlier_start_bound (a : PulseInitial q) (hs : Alarm.Thermal.Slender y)
    (hj : (j₀) < s.grid.k) (hS : (a₀).S ≤ A^i*s.startTime)
    (p : PT) (hu : 0 ≤ u) (hd : u*r ≤ dist p.1 p.2)
    (X : TangentV) (hX : TrialBudget s w (r₀) X H)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hp : RateProbes s K)
    (hr : (1+allGain m K)^(j₀) ≤ A^j)
    (hn : 0 < n) (hy : Bound ν₀ n (h₀).width (A^5/s.startTime)) :
    Bound ((ν₀).restrict ((h₀).safe (j₀))) n
      (d.rowEntry (Nat.zero_le (endIndex)) X e.bound e.arc p)
      (earlierStartCost a A i j*earlierStartFactor a u*H) := by
  have ha := s.pos
  have hb := q.setup.bound
  have h₁ : (a₀).S ≤ 1 := by rw [d.point_time]; exact pow_le_one₀ (Real.exp_pos _).le hs.1
  have hx := d.trial_earlier_start_near_bound e hg hp h₁ hS hr X hX p hn hy
  rcases (hX.nn).eq_or_lt with hH | hH
  · rw [←hH] at hx ⊢
    simpa only [mul_zero,zero_mul] using hx
  rcases le_total u (max 20000000 a.C) with h | h
  · exact hx.mono (earlier_start_cost_small ha a h hH.le i j)
  let L₀ := earlierStartL a A i
  have hl : q.setup.potential*A^i ≤ L₀ := le_add_of_nonneg_left (by positivity)
  have hc : a.C ≤ L₀ := by
    unfold L₀ earlierStartL
    linarith only [le_abs_self a.C, show 0 ≤ q.setup.potential*A^i by positivity]
  have hl' : 1 ≤ L₀ := by
    unfold L₀ earlierStartL
    linarith only [abs_nonneg a.C, show 0 ≤ q.setup.potential*A^i by positivity]
  exact (d.trial_earlier_start_far_bound e a hs hj hS hl hc hl' (max_le_iff.mp h).1 (max_le_iff.mp h).2
    p hd X hH hX hg hp hr hn hy).mono (earlier_start_cost_large ha a hu hH.le i j)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialStart2Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
variable {u H : ℝ} {a : PulseInitial q}

theorem trial_earlier_start_prepared (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (a : PulseInitial q) :
    ∃ r' : ℕ, ∀ n : ℕ, 0 < n → ∀ᶠ N in atTop, ∀ {A θ M J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
      ∀ p : ℕ, ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ) (e : s.Shot y),
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        Real.exp y ≤ (⌊A⌋₊:ℝ)^p * Tangent.Radii.radius N A θ 0 →
        ∀ (X : TangentV) {H : ℝ},
        TrialBudget s w (Tangent.Radii.radius N A θ 0) X H →
        ∀ (v : PT) {u : ℝ}, 0 ≤ u → u*Real.exp y ≤ dist v.1 v.2 →
        Bound ((ν₀).restrict (d.room.self_of_nhds.safe (s.grid.firstFace y))) n
          (d.rowEntry (Nat.zero_le (Tangent.Radii.count N A θ)) X e.bound e.arc v)
          (earlierStartCost a A (p*2+4) ((p*2+4)*r')*earlierStartFactor a u*H) := by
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
  exact d.trial_earlier_start_bound e a hsmall hj hS v h₀' hd X hX hg hp (hr hj ht') hn hy

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialStart3Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
variable {u H : ℝ} {a : PulseInitial q}
variable {X : TangentV} {κ η K₀ : ℝ}

def TrialEarlierStartRows (a : PulseInitial q) (k f g : ℕ) (κ η K₀ : ℝ) :=
  ∀ (l : ℕ), l ≤ k+1 → ∀ (hl : l ≤ endIndex)
    (X : TangentV) {H : ℝ}, TrialBudget s w (r₀) X H →
    ∀ (p : PT) {u : ℝ}, 0 ≤ u → u*r ≤ dist p.1 p.2 →
    let S := (h₀).safe (j₀)
    let L := d.motionAmount X H κ η (↑(2*f:ℕ)) K₀ u k
    let P₀ := earlierStartCost a A (f*2+4) ((f*2+4)*g)*earlierStartFactor a u*
      (A^f*d.paperMajor X H k)
    Bound ((ν₀).restrict S) 128 (d.rowEntry hl X e.bound e.arc p) (L+P₀)

theorem trial_earlier_start_rows (a : PulseInitial q) (hk : k < endIndex)
    (hl : rad k ≤ r) (hs : r ≤ (⌊A⌋₊:ℝ)^f * (r₀))
    (h : d.TrialNearWindow e k f κ η K₀) (g : ℕ)
    (hb : ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (r₀) X H →
      ∀ (v : PT) {u : ℝ}, 0 ≤ u → u*r ≤ dist v.1 v.2 →
      Bound ((ν₀).restrict ((h₀).safe (j₀))) 128
        (d.rowEntry (Nat.zero_le (endIndex)) X e.bound e.arc v)
        (earlierStartCost a A (f*2+4) ((f*2+4)*g)*earlierStartFactor a u*H)) :
    d.TrialEarlierStartRows e a k f g κ η K₀ := by
  intro l hl' hl₀ X H hX p u hu hd S L P₀
  have hm := (h X hX 0 (Nat.zero_le _) hs l (Finset.mem_Icc.mpr
    ⟨Nat.zero_le l,hl'⟩) p u hu).1 hd
  have hx := (hb X hX p hu hd).mono (mul_le_mul_of_nonneg_left
    (d.earlier_start_major hk hl hs (hX.nn) X)
    (earlier_start_adjust a s.pos _ _ _))
  refine (hm.add hx (by decide)).major (d.rowEntry_measured hl₀ X e.bound e.arc p) ?_
  filter_upwards [ae_restrict_of_ae (d.annularEntry_eq e (Nat.zero_le _) hl₀ X p)] with z hz
  rw [hz,sub_add_cancel]

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialStart4Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {X : TangentV} {H η δ S : ℝ} {a : PulseInitial q} {g : ℕ} {e}
variable {D' E' : Set (ℕ → Ω)} {Y₀ : (ℕ → Ω) → ℝ}
local notation "Pairs" => ((ℕ → Ω) × (ℕ → Ω))
theorem trial_earlier_first_center (p : PT)
    (h : d.EarlierFirstTwins e D' E' p.1 128 U₀ R δ S)
    (hb : d.BareObservation e D' n Y₀)
    (hx : TrialBudget s w (r₀) X H)
    (hs : d.TrialEarlierStartRows e a k f g κ η K₀)
    (hR : 0 ≤ R) :
    let T := d.rowEntry (Nat.zero_le (endIndex)) X e.bound e.arc p
    let A₀ := (h₀).safe (obs)
    let μ := (twins W (testing U₀ p.1)).restrict (A₀ ×ˢ A₀)
    ∃ V : Pairs → ℝ,
      Bound μ 128 V (d.earlierFirstAmount e X a k f g H κ η K₀ δ R S p) ∧
      ∀ᵐ b ∂μ, b.1 ∉ D' → b.2 ∉ D' → b.1 ∉ E' → b.2 ∉ E' →
        ‖T b.1 - T b.2‖ ≤ V b := by
  intro T A₀ μ
  have hc := (rawInfo W (testing U₀ p.1)).le
  have hA := (h₀).safe_meas e.bound
  unfold earlierFirstAmount
  dsimp only
  split
  · rename_i hnear
    let V := forward (r₀) w.2.1.2.1 X
    obtain ⟨Y,hY,hy⟩ := h
    have hu := (hY.scale (shortSize s V)).scale (earlierDecayFloor δ A (R/obsR))
    rw [Real.norm_of_nonneg (shortSize_nn s V),
      Real.norm_of_nonneg (show 0 ≤ earlierDecayFloor δ A (R/obsR) from (Real.exp_pos _).le)] at hu
    refine ⟨_,(hu.mono_measure Measure.restrict_le_self).mono (le_of_eq (by unfold V; ring)),?_⟩
    have hT : ∀ᵐ z ∂ν₀, z ∈ A₀ → T z = d.earlierFirstEntry e V p z := by
      filter_upwards [hb.2 X] with z hz h₁
      unfold T rowEntry
      rw [d.runningRow_block]
      change Reading.report (obsA).positive (d.pointRow e (Nat.zero_le _) X z) p = _
      rw [((hz h₁).2 p).2 0 (Nat.zero_le _),Finset.Ico_self,Finset.sum_empty,add_zero]
      rfl
    filter_upwards [ae_restrict_of_ae (hy V),ae_restrict_mem (hA.prod hA),
      ae_restrict_of_ae ((Twin.first ν₀ hc).quasiMeasurePreserving.ae hT),
      ae_restrict_of_ae ((Twin.second ν₀ hc).quasiMeasurePreserving.ae hT)] with b hh ht h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁ ht.1,h₂ ht.2,norm_sub_rev]
    exact (hh h₃ h₄ h₅ h₆ ht.1 ht.2 p (by rw [dist_self]; positivity) hnear).trans_eq
      (by simp only [smul_eq_mul]; ring)
  rename_i hfar
  have hu : 0 ≤ R/240/Real.exp y := by positivity
  have hd : R/240/Real.exp y*Real.exp y ≤ dist p.1 p.2 := by
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne']
    exact (not_le.mp hfar).le
  have hh := hs 0 (Nat.zero_le _) (Nat.zero_le _) X hx p hu hd
  obtain ⟨Y,hY,hy⟩ := cap_on_twins (Twin.first ν₀ hc) (Twin.second ν₀ hc) hA hh.capped
  exact ⟨Y,hY,hy.mono fun _ hv _ _ _ _ => hv⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialStart5Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {X : TangentV} {H η δ S : ℝ} {a : PulseInitial q} {g : ℕ} {e}
variable {D' E' : Set (ℕ → Ω)} {Y₀ : (ℕ → Ω) → ℝ}
local notation "Pairs" => ((ℕ → Ω) × (ℕ → Ω))
variable (d) in

def TrialEarlierFirstRows (e : s.Shot y) (D E : Set (ℕ → Ω)) (a : PulseInitial q)
    (k f g : ℕ) (κ η K₀ U R δ S : ℝ) :=
  ∀ (l : ℕ), l ≤ k+1 → ∀ (hl : l ≤ endIndex)
    (X : TangentV) {H : ℝ}, TrialBudget s w (r₀) X H →
    ∀ (v : PT) (u : ℝ), 0 ≤ u → u*Real.exp y ≤ U →
    (motionBoundary φ m ≤ u → ∀ j < l, u/2*Real.exp y+motionWindow M N θ*rad j ≤ U) →
    let T := d.rowEntry hl X e.bound e.arc v
    let A₀ := d.room.self_of_nhds.safe (s.grid.firstFace y)
    let μ := (twins W (testing U v.1)).restrict (A₀ ×ˢ A₀)
    let L := d.motionAmount X H κ η (↑(2*f:ℕ)) K₀ u k
    ∃ V : Pairs → ℝ, Bound μ 128 V (d.earlierFirstAmount e X a k f g H κ η K₀ δ R S v+2*L) ∧
      ∀ᵐ b ∂μ, b.1 ∉ D → b.2 ∉ D → b.1 ∉ E → b.2 ∉ E → ‖T b.1 - T b.2‖ ≤ V b

theorem trial_earlier_first_rows
    (h : ∀ x, d.EarlierFirstTwins e D' E' x 128 U₀ R δ S)
    (hb : d.BareObservation e D' n Y₀)
    (hs : d.TrialEarlierStartRows e a k f g κ η K₀)
    (hm : d.TrialNearWindow e k f κ η K₀) (hcut : Real.exp y ≤ (⌊A⌋₊:ℝ)^f * (r₀))
    (hR : 0 ≤ R) :
    d.TrialEarlierFirstRows e D' E' a k f g κ η K₀ U₀ R δ S := by
  intro l hl hl' X H hx v u hu hU hw T A₀ μ L
  obtain ⟨V,hV,hv⟩ := trial_earlier_first_center v (h v.1) hb hx hs hR
  have hc := (rawInfo W (testing U₀ v.1)).le
  have hA := (h₀).safe_meas e.bound
  have hd := hm X hx 0 (Nat.zero_le _) hcut l (Finset.mem_Icc.mpr ⟨Nat.zero_le _,hl⟩)
  obtain ⟨Y,hY,hy⟩ := (hd v u hu).2 U₀ hU (fun ha j hj => hw ha j (Finset.mem_Ico.mp hj).2)
  have he : Capped μ 128 (fun z =>
      d.annularEntry e 0 l X v z.1 - d.annularEntry e 0 l X v z.2) (2*L) := by
    refine (cap_on_twins (Twin.first ν₀ hc) (Twin.second ν₀ hc) hA hy.capped).major ?_
    filter_upwards [ae_restrict_of_ae (Twin.same ν₀ hc hY)] with z hz
    rw [hz,sub_sub_sub_cancel_right]
  obtain ⟨W₀,hW,hw'⟩ := he
  refine ⟨_,hV.add hW (by decide),?_⟩
  have heq := d.annularEntry_eq e (Nat.zero_le _) hl' X v
  filter_upwards [hv,hw',ae_restrict_of_ae ((Twin.first ν₀ hc).quasiMeasurePreserving.ae heq),
    ae_restrict_of_ae ((Twin.second ν₀ hc).quasiMeasurePreserving.ae heq)] with b hb ht h₁ h₂ h₃ h₄ h₅ h₆
  have hh := (norm_add_le _ _).trans (add_le_add (hb h₃ h₄ h₅ h₆) ht)
  rw [h₁,h₂] at hh
  refine le_trans (le_of_eq ?_) hh
  exact congrArg norm (by unfold T; abel)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialStart6Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}
open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}
variable {τ T S F₀ : ℝ} {a₀ : PulseInitial q} {g₁ g₂ : ℕ}

theorem trial_jump_base_estimates {hk : k < endIndex}
    (hX : TrialBudget s w (r₀) X H₁)
    (hl : rad k ≤ Real.exp y) (hs : Real.exp y ≤ (n₀)^(f+2)*(r₀))
    (hQ : Real.exp (-A)*H₁ ≤ d.paperMajor X H₁ k)
    (hK : 2 ≤ K₀) (_hρ : 0 < ρ) (hr : ρ ≤ η) (hδ : ρ ≤ a₀.γ/2)
    (hu : 0 ≤ u) (hv : ρ*u ≤ A) :
    let Q := d.paperMajor X H₁ k
    let T := jumpBaseFactor φ m a₀ N θ A κ η S f g₁
    let Y := d.motionAmount X H₁ κ η (↑(2*(f+2):ℕ)) K₀ u k
    let i := (f+2)*2+4
    let P₀ := earlierStartCost a₀ A i (i*g₁)*earlierStartFactor a₀ u*(A^(f+2)*Q)
    Y+P₀+Real.exp (-2*A)*H₁ ≤ T*(Real.exp (-(ρ*u))*Q) ∧
    ∀ R : ℝ, ρ*u ≤ δ*(R/Real.exp y) →
      S*shortSize s (forward (r₀) w.2.1.2.1 X)*earlierDecayFloor δ A (R/Real.exp y)
        + 2*Y+Real.exp (-2*A)*H₁ ≤ T*(Real.exp (-(ρ*u))*Q) := by
  intro Q T Y i P₀
  let Z := jumpMotionFactor φ m N θ κ η f
  let D := earlierStartCost a₀ A i (i*g₁)
  let G := Real.exp (a₀.γ/2*max 20000000 a₀.C)
  have hH := hX.nn
  have ha := s.pos
  have h₀' : 0 ≤ Q := (mul_nonneg (Real.exp_pos _).le hH).trans hQ
  have hm := jump_motion_sum (κ:=κ) (f:=f) hk.le hH hQ hu hK hr hv
  have hf := (jump_floors s.pos.le hH hK hQ hv).1
  constructor
  · have hh : earlierStartFactor a₀ u ≤ G * Real.exp (-(ρ*u)) := by
      unfold G earlierStartFactor
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hδ hu])
    have hd : D ≤ ‖D‖ := (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
    have hg : Z+‖D‖*G*A^(f+2)+1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul hd hh (Real.exp_pos _).le
      (norm_nonneg _)) (by positivity : 0 ≤ A^(f+2)*Q)
    refine (add_le_add (add_le_add hm h₁) hf).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hg
        (by positivity : 0 ≤ Real.exp (-(ρ*u))*Q)))
    unfold Q Z
    ring
  intro R hR
  let v₀ := forward (r₀) w.2.1.2.1 X
  have hh : shortSize s v₀ ≤ 4*(A^(f+2)*Q) :=
    hX.short.trans (mul_le_mul_of_nonneg_left (d.earlier_start_major hk hl hs hH X) (by norm_num))
  have hd : S ≤ ‖S‖ := (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
  have he : earlierDecayFloor δ A (R/Real.exp y) ≤ Real.exp (-(ρ*u)) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_min hR hv))
  have h₁ := mul_le_mul (mul_le_mul hd hh (shortSize_nn s v₀) (norm_nonneg _))
    he (Real.exp_pos _).le (by positivity)
  have h₂ : ‖S‖*(4*A^(f+2)) + 2*Z + 1 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have h₃ := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)
  refine (add_le_add (add_le_add h₁ h₃) hf).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₂
      (by positivity : 0 ≤ Real.exp (-(ρ*u))*Q)))
  unfold Q Z
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialStart7Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}
open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}
variable {τ T S F₀ : ℝ} {a₀ : PulseInitial q} {g₁ g₂ : ℕ}

theorem trial_jump_base_rows {e : s.Shot y} (hk : k < endIndex)
    (hX : TrialBudget s w (r₀) X H₁)
    (hl : rad k ≤ Real.exp y) (hs : Real.exp y ≤ (n₀)^(f+2)*(r₀))
    (hQ : Real.exp (-A)*H₁ ≤ d.paperMajor X H₁ k)
    (hK : 2 ≤ K₀) (hρ : 0 < ρ) (hr : ρ ≤ η) (hδ : ρ ≤ a₀.γ/2)
    (hρ' : ρ*E ≤ 1) (hχ : ρ*earlierDilation n ≤ δ) (hE : E ≤ A) (hA : 1 ≤ A)
    (hp : d.TrialEarlierStartRows e a₀ k (f+2) g₁ κ η K₀)
    (hc : ∀ {U : ℝ}, D₀*Real.exp y ≤ U → U ≤ A^3*Real.exp y →
      d.TrialEarlierFirstRows e D₁ D₂ a₀ k (f+2) g₁ κ η K₀ U (U/earlierDilation n) δ S)
    (hD : MeasurableSet D₁) (hD' : MeasurableSet D₂)
    (hrisk : (ν₀).real (d.jumpAllowed y D₁ D₂)ᶜ ≤ Real.exp (-256*((historyExponent m+60)*A)))
    (hglobal : ∀ {l : ℕ} (hl : l ≤ endIndex) (p : PT), Bound ν₀ 256 (d.rowEntry hl X e.bound e.arc p)
      (Real.exp ((historyExponent m+56)*A)*H₁)) :
    d.JumpInner e X k H₁ E D₀ ρ (jumpBaseFactor φ m a₀ N θ A κ η S f g₁)
      (earlierDilation n*240) := by
  intro l hj hl₀ p V u hu hv T
  have he : ρ*u ≤ A := (mul_le_mul_of_nonneg_left hv hρ.le).trans (by
    rw [←mul_assoc]
    exact mul_le_of_le_one_left s.pos.le hρ')
  have hamt := trial_jump_base_estimates (δ:=δ) (d:=d) (hk:=hk) (κ:=κ) (S:=S) (g₁:=g₁) hX
    hl hs hQ hK hρ hr hδ hu he
  let S₀ := d.room.self_of_nhds.safe (s.grid.firstFace y)
  let S₁ := d.jumpAllowed y D₁ D₂
  have hS : S₁ ⊆ S₀ := Set.inter_subset_left
  have hm : MeasurableSet S₁ := d.jumpAllowed_meas e hD hD'
  have hg := hglobal hl₀ p
  have hH := hX.nn
  constructor
  · intro hd
    have hu₀ := (hp l hj hl₀ X hX p hu hd).indicator (d.room.self_of_nhds.safe_meas e.bound)
    refine Bound.mono (Twin.jump_point_transfer (hm:=(rawInfo W (testing 0 p.1)).le)
      hA hH hm hrisk hg ?_) hamt.1
    have hi := hu₀.lift _ (Twin.first ν₀ (rawInfo W (testing 0 p.1)).le)
    refine (hi.capped.mono_measure Measure.restrict_le_self).major ?_
    filter_upwards [ae_restrict_mem (hm.prod hm)] with z hz
    change ‖V z.1‖ ≤ ‖S₀.indicator V z.1‖
    rw [indicator_of_mem (hS hz.1)]
  intro U hU hU₀ hU₁ hd hw
  have hA₁ : E*A ≤ A^3 := by
    refine le_trans ?_ (pow_le_pow_right₀ hA (by decide : 2 ≤ 3))
    rw [sq];exact mul_le_mul_of_nonneg_right hE s.pos.le
  have hd' : dist p.1 p.2 ≤ U/earlierDilation n/240 := by rwa [div_div]
  obtain ⟨Y,hY,hy⟩ := hc hU₀ (hU₁.trans (mul_le_mul_of_nonneg_right hA₁
    (Real.exp_pos _).le)) l hj hl₀ X hX p u hu hU hw
  have h₁ : 0 < earlierDilation n := by unfold earlierDilation;positivity
  have h₂ : ρ*u ≤ δ*(U/earlierDilation n/Real.exp y) := by
    rw [div_div,←mul_div_assoc,le_div_iff₀ (by positivity)]
    calc
      _ = ρ*earlierDilation n*(u*Real.exp y) := by ring
      _ ≤ δ*U := mul_le_mul hχ hU (by positivity) ((mul_pos hρ h₁).le.trans hχ)
  have he' := hamt.2 _ h₂
  unfold earlierFirstAmount at hY
  simp only [if_pos hd'] at hY
  refine Bound.mono (Twin.jump_local_transfer (hm:=(rawInfo W (testing U p.1)).le)
    hA hH hm hrisk hg ?_) he'
  let μ := twins W (testing U p.1)
  have hμ : μ.restrict (S₁ ×ˢ S₁) ≤ μ.restrict (S₀ ×ˢ S₀) :=
    Measure.restrict_mono (Set.prod_mono hS hS) le_rfl
  refine ⟨Y,hY.mono_measure hμ,?_⟩
  filter_upwards [ae_restrict_mem (hm.prod hm),ae_mono hμ hy] with z hz hy
  exact hy hz.1.2.1.2 hz.2.2.1.2 hz.1.2.2 hz.2.2.2

end Board
end Gauge
end Critical.Shield.Method.Vary
end