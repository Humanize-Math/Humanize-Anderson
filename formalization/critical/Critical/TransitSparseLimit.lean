import Critical.TransitSparseMarked
import Critical.TransitCloudClosed
import Critical.MeterResponseCost
import Critical.StaySup

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseLimitInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room Spatial
variable {Y c D : ℝ} (a : s.Account Y) {z : ℕ → Ω} {u : ℕ → Input}
  (g : ∀ i, s.Room (u i))

/-- The good bound as a closed test of the actual moving inverse. -/
def Shade (c D : ℝ) (z : ℕ → Ω) :=
  ∀ l, l < j₀ → Real.exp (-A/30) ≤ s.grid.t (l+1) →
    ∀ x b : UnitTorus, ∀ᵐ u ∂(volume : Measure UnitTorus), dist u b ≤ Real.exp y →
      ‖blur s l ((a₀).G z (heatAtom y x)) u‖ ≤ Real.exp (-c*(dist b x/Real.exp y))*D

private theorem shade_closed (b : UnitTorus) (r D : ℝ) :
    IsClosed {f : UnitTorusL2 | ∀ᵐ u ∂(volume : Measure UnitTorus),
      dist u b ≤ r → ‖f u‖ ≤ D} := by
  apply IsSeqClosed.isClosed
  intro u f hu hf
  obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hh : ∀ᵐ v ∂(volume : Measure UnitTorus), ∀ i, dist v b ≤ r → ‖u (n i) v‖ ≤ D :=
    ae_all_iff.mpr fun i => hu (n i)
  filter_upwards [hh,hn] with v hv hlim
  exact fun h => le_of_tendsto hlim.norm (.of_forall fun i => hv i h)

include a in
theorem moving_green
    (he : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0)) :
    Tendsto (fun i => ((g i).contact p.bound p.arc).G z) atTop (𝓝 ((a₀).G z)) := by
  let T := RealAxis.HeatSymbol.time (-y)/β
  let M := q.setup.potential/s.startTime
  let C := T*(8*(1+M*T)+T)*Real.exp (historyExponent m*A)
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (g := fun i => C*|charge Y (g i) h z|) (fun i => ?_) (by simpa using he.const_mul C))
  have hc := covers_dist a (g i) h z
  let F := Real.exp (historyExponent m*A) * charge Y (g i) h z
  have hf : charge Y (g i) h z ≤ F := le_mul_of_one_le_left (dist_nonneg.trans hc)
    (Real.one_le_exp_iff.mpr (mul_nonneg (historyExponent_nonneg m) s.pos.le))
  have h₀ := (dist_nonneg.trans hc).trans hf
  have h₁ : ∀ l k, |(g i).data.G l k - h.data.G l k| ≤ F :=
    fun l k => ((g i).matrix_dist h l k).trans (hc.trans hf)
  have h₂ : ‖((g i).stage (j₀)).V (restore W z) - (h.stage (j₀)).V (restore W z)‖ ≤ F :=
    history_exp (g i) h z p.bound (covers_matrix a (g i) h z) (covers_field a (g i) h z)
  dsimp only
  rw [dist_eq_norm,abs_of_nonneg (dist_nonneg.trans hc)]
  unfold C
  rw [mul_assoc]
  exact VaryMatrix.inverse_lip (d := (g i).stage (j₀)) (e := h.stage (j₀)) (s := -y)
    (C := T) (g i).cube h.cube ((g i).kinetic_stage _) (h.kinetic_stage _) h₀ h₁ h₂
    (h.bounded p.bound _) (((g i).contact p.bound p.arc).inverse z) ((a₀).inverse z)
    (((g i).contact p.bound p.arc).solve z).choose_spec.2 ((a₀).solve z).choose_spec.2

include a in
theorem shade_open (hz : ¬ Shade p h c D z)
    (he : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ¬ Shade p (g i) c D z := by
  unfold Shade at hz
  simp only [not_forall] at hz
  obtain ⟨l,hl,ht,x,b,hb⟩ := hz
  have hg : Continuous (fun T : UnitTorusOperator => blur s l (T (heatAtom y x))) := by
    fun_prop
  have hf := (hg.tendsto _).comp (moving_green p h a g he)
  have hh := shade_closed b (Real.exp y) (Real.exp (-c*(dist b x/Real.exp y))*D)
  filter_upwards [hf.eventually (hh.isOpen_compl.mem_nhds hb)] with i hi
  exact fun h' => hi (h' l hl ht x b)

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
