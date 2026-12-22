import Critical.TransitArcDropCompare
import Critical.TransitArcPrefixLocal
import Critical.ContactBridgePath

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcDropLimitInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 210000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)



variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

structure CrossRange (m : Method q.setup) (φ : UnitTorusMollifier)
    (B κ : ℝ) (d : GridDrop.Rates β C Z θ₁) : Prop where
  decay : CrossDecay β κ
  size : 13 ≤ C
  spread : 8*m.separation φ (2+1) B ≤ Z
  share : θ₁ ≤ κ/6

theorem cross_range (m : Method q.setup) (φ : UnitTorusMollifier)
    (B C₀ Z₀ θ₀ : ℝ) (ht : 0 < θ₀) :
    ∃ C Z θ₁ κ, ∃ d : GridDrop.Rates β C Z θ₁,
      C₀ ≤ C ∧ Z₀ ≤ Z ∧ θ₁ ≤ θ₀ ∧ CrossRange m φ B κ d := by
  obtain ⟨κ,hκ⟩ := cross_decay q.beta
  let θ₁ := min θ₀ (κ/6)
  have he : 0 < θ₁ := lt_min ht (div_pos hκ.1 (by norm_num))
  let C := max C₀ 13
  obtain ⟨Z,hZ,hz,hh,hs⟩ := ((eventually_ge_atTop Z₀).and ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop ((2*C+β)/(θ₁/16))).and
      (eventually_ge_atTop (8*m.separation φ (2+1) B))))).exists
  have hp := (div_le_iff₀ (by positivity : 0 < θ₁/16)).mp hh
  refine ⟨C,Z,θ₁,κ,⟨q.beta,hz,he,hp.trans_eq (mul_comm _ _)⟩,
    le_max_left _ _,hZ,min_le_left _ _,hκ,le_max_right _ _,hs,min_le_right _ _⟩

structure CrossWindow (q : Plan β) (B N C κ : ℝ) : Prop where
  floor : 1 ≤ (⌊N⌋₊:ℝ)
  onset : 8*(2+1+B+1)+2 ≤ N
  pi : ∀ S : ℝ, S ≤ Real.exp (-2*β*N) → 2*Real.pi*Real.sqrt S ≤ 1
  bound : Room.jumpBound q κ ≤ Real.exp (C*N)
  fourth : (Room.jumpBound q κ)^4 ≤ Real.exp (β/4*N)
  error : insertionError (β/2) κ (4*q.setup.M) q.setup.potential ≤ Real.exp N

theorem CrossRange.windows (h : CrossRange m φ B κ d) :
    ∀ᶠ N in atTop, CrossWindow q B N C κ := by
  have hc : 0 < C := by linarith only [h.size]
  have hb : 0 < β/4 := div_pos q.beta (by norm_num)
  have h₁ := (tendsto_id : Tendsto (fun u : ℝ => u) atTop atTop).const_mul_atTop hc
  have h₂ := (tendsto_id : Tendsto (fun u : ℝ => u) atTop atTop).const_mul_atTop hb
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (8*(2+1+B+1)+2),
    small_sections q.beta,(Real.tendsto_exp_atTop.comp h₁).eventually
      (eventually_ge_atTop (Room.jumpBound q κ)),(Real.tendsto_exp_atTop.comp h₂).eventually
      (eventually_ge_atTop ((Room.jumpBound q κ)^4)),Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop (insertionError (β/2) κ (4*q.setup.M) q.setup.potential))]
    with N hn hn' hπ hL hU hE
  exact ⟨by linarith only [Nat.lt_floor_add_one N,hn],hn',fun _ ht => (hπ _ ht).2,hL,hU,hE⟩

variable {F n τ : ℝ}
private theorem grow_error (hd : 0 < δ) (hm : 0 ≤ F) (hK : 0 ≤ K) (hn : 0 ≤ n)
    (ht : Real.exp (-6*n) ≤ τ) (κ : ℝ) :
    insertionError δ κ F (K/τ) ≤ insertionError δ κ F K * Real.exp (12*n) := by
  let e := Real.exp (6*n)
  have he : 1 ≤ e := Real.one_le_exp_iff.mpr (by positivity)
  have he' : Real.exp (-6*n) = e⁻¹ := by rw [neg_mul,Real.exp_neg]
  have hp := (Real.exp_pos _).trans_le ht
  have hh : K/τ ≤ K*e := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [he'] at ht
    exact (inv_anti₀ (by unfold e; positivity) ht).trans_eq (inv_inv e)
  have h₁ := add_le_add hh hh
  have h₂ : 1+K/τ/δ ≤ e + K*e/δ := add_le_add he (div_le_div_of_nonneg_right hh hd.le)
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by unfold e; positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (add_nonneg
    (remote_nonneg hd κ 1) (remote_nonneg hd κ 2))
  have h₅ := stateCost_nonneg hd κ
  refine (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 2*F*stateCost δ κ)).trans_eq ?_
  rw [show Real.exp (12*n) = e*e by unfold e; rw [← Real.exp_add]; congr 1; ring]
  unfold insertionError
  ring


theorem desk_error (hh : CrossRange m φ B κ d) (h : CrossWindow q B N C κ) :
    Room.jumpError s κ ≤ Real.exp (C*N) := by
  have ht : Real.exp (-6*N) ≤ s.startTime :=
    micro_bottom (by norm_num) (s.start 0).hb h.onset
      (by rw [record_length]; linarith only [s.pos])
  refine (grow_error (half_pos q.beta) (mul_nonneg (by norm_num) q.setup.nonneg)
    q.setup.bound s.pos.le ht κ).trans ((mul_le_mul_of_nonneg_right h.error
      (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hh.size s.pos.le]

namespace Room
variable {s} (h : s.Room (-N,x,0)) {i₀ : ℕ}

theorem desk_geometry (hh : CrossRange m φ B κ d) (hw : CrossWindow q B N C κ)
    (hi : i₀ < s.grid.k) :
    8*m.padding φ h.data.i s.grid i₀ ≤ (Z*N)*Real.sqrt (s.grid.t (i₀+1)) ∧
    16*m.cellRadius s.grid ⌊N⌋₊ i₀ ≤ (Z*N)*Real.sqrt (s.grid.t (i₀+1)) := by
  have he : 8*m.separation φ (2+1) B*(⌊N⌋₊:ℝ) ≤ Z*N :=
    mul_le_mul hh.spread (Nat.floor_le s.pos.le) (Nat.cast_nonneg _)
      (d.sep.le)
  obtain ⟨_,h₁,h₂⟩ := jump_geometry φ (m:=m) (i:=(record s.pos 0).i) (r:=s.grid)
    (by norm_num : (0:ℝ) ≤ 2+1) (s.start 0).hb hw.floor hi he
  refine ⟨?_,h₂⟩
  rw [padding,h.epsilon,← record_scale s.pos (0:State)]
  exact h₁

end Room
end Gauge
end Critical.Shield.Method.Vary
