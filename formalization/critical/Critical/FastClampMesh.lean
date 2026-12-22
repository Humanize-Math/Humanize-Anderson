import Critical.FastGrowthGauge
import Critical.FastClampTable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastClampMeshInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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

open Meter.Trace.Growth
local notation "I₀" => continuum

theorem travel_time :
    s.grid.logPoint s.grid.k - s.grid.logPoint 0 ≤ 3*N := by
  let g := s.grid
  have ht := s.start 0
  have hs : Real.exp (-6*N) ≤ g.t 0 :=
    (micro_bottom ht.hl ht.hb ht.bottom ht.high).trans (g.first _ (Nat.zero_le _))
  have he : Real.exp (-3*N) ≤ Real.sqrt (g.t 0) := by
    rw [Real.le_sqrt (Real.exp_pos _).le (g.pos _).le,sq,←Real.exp_add]
    rwa [show -3*N+ -3*N= -6*N by ring]
  have h₀ : -3*N ≤ g.logPoint 0 := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    exact (Real.le_log_iff_exp_le (Real.sqrt_pos.mpr (g.pos _))).mpr he
  have h₁ : g.logPoint g.k ≤ 0 := by
    rw [Mesh.logPoint,min_self]
    exact Real.log_nonpos (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (g.unit _ le_rfl))
  change g.logPoint g.k - g.logPoint 0 ≤ _
  linarith only [h₀,h₁]

structure ReadyMesh (β M K A N δ : ℝ) : Prop where
  fine : Fine β M K A N δ
  width : K^2*N^(-δ) ≤ 1/2
  large : K^2 ≤ N
  wire : Meter.Trace.wireCost none*(net β M/N) ≤ 8*I₀
  cost : A*(net β M/N) ≤ 4*I₀

theorem fine_large (hβ : 0 < β) (M K A : ℝ) (hd : 0 < δ) (hu : δ < 1) :
    ∀ᶠ N in atTop, ReadyMesh β M K A N δ := by
  have hc := Meter.Trace.continuum_pos
  have he : Tendsto (fun n : ℝ => K^2*n^(-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hd).const_mul (K^2)
  have hv : Tendsto (fun n : ℝ => net β M/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hh (C : ℝ) : Tendsto (fun n : ℝ => C*(net β M/n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hv.const_mul C
  filter_upwards [sufficient hβ M K A hu,he.eventually (gt_mem_nhds (by norm_num :
    (0:ℝ)<1/2)),eventually_ge_atTop (K^2),
    (hh (Meter.Trace.wireCost none)).eventually (gt_mem_nhds (by positivity : 0 < 8*I₀)),
    (hh A).eventually (gt_mem_nhds (by positivity : 0 < 4*I₀))] with N hf h₁ h₂ h₃ h₄
  exact ⟨hf,h₁.le,h₂,h₃.le,h₄.le⟩

structure Ample (K : ℝ) : Prop where
  long : 6 ≤ K
  price : 20*I₀ ≤ K
  inverse : 1/(4*I₀) ≤ K

theorem ample_large : ∀ᶠ K in atTop, Ample (K/2) := by
  filter_upwards [eventually_ge_atTop (12:ℝ),eventually_ge_atTop (40*I₀),
    eventually_ge_atTop (2*(1/(4*I₀)))] with K h₁ h₂ h₃
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃]⟩

theorem ReadyMesh.rate (h : ReadyMesh β M₀ K A N δ)
    (hA : Meter.Trace.Near A) (hk : Ample K)
    (ha : ‖a‖ ≤ Meter.radius) (hs : ‖a‖ ≤ net β M₀/N) (hl : ‖L‖ ≤ 1) :
    Meter.leading a ≤ K ∧ 1/Meter.leading a ≤ K ∧ |Meter.leadingMark a L| ≤ K := by
  have hc := Meter.Trace.continuum_pos
  have hu := (mul_le_mul_of_nonneg_left hs hA.positive).trans h.cost
  have he : |8*I₀-Meter.leading a| ≤ 4*I₀ := (hA.value a ha).trans hu
  have hd : |8*Meter.Trace.target (some L)-Meter.leadingMark a L| ≤ 4*I₀ :=
    (hA.derivative a ha L).trans ((mul_le_of_le_one_right
      (mul_nonneg hA.positive (norm_nonneg _)) hl).trans hu)
  have h₀ : |Meter.Trace.trMark L| ≤ 4 := (Meter.Trace.trMark_le L).trans
    (mul_le_of_le_one_right (by norm_num) hl)
  have hh : |8*Meter.Trace.target (some L)| ≤ 16*I₀ := by
    rw [Meter.Trace.target,abs_mul,abs_neg,abs_mul,abs_div,abs_of_pos hc,
      abs_of_pos (by norm_num : (0:ℝ)<8),abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul_of_nonneg_right h₀ hc.le]
  refine ⟨by linarith only [hc,abs_le.mp he,hk.price],
    (one_div_le_one_div_of_le (by positivity : 0 < 4*I₀) ?_).trans hk.inverse,?_⟩
  · linarith only [abs_le.mp he]
  exact (abs_le.mpr ⟨by linarith only [abs_le.mp hd,abs_le.mp hh,hk.price],
    by linarith only [abs_le.mp hd,abs_le.mp hh,hk.price]⟩)

end Gauge
end Critical.Shield.Method.Vary
