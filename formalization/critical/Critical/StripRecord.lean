import Critical.StripBody
import Critical.SeedPrincipal

/-! A total record map. Outside the physical range use a fixed record.
All identities and continuity statements for the map below are
restricted to the physical range. -/
noncomputable section
namespace Critical.Trajectory.Body
open Set FixedMass Modes
set_option maxHeartbeats 350000
variable {N β J : ℝ} (hN : 0 < N) (x : Body)

def base (N : ℝ) : Body := (0,Real.pi / Real.sqrt N,0)

include hN in
theorem base_inside : Inside N (base N) := by
  constructor
  · change Real.pi / Real.sqrt N * Real.sqrt N ∈ _
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hN).ne']
    exact ⟨le_rfl,by linarith only [Real.pi_pos]⟩
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · change ‖(0:Lifts.MatrixData)‖ ≤ _
    norm_num

open Classical in
def record (hN : 0 < N) (x : Body) : Record.Point N 2 :=
  if h : Inside N x then point x hN h else point _ hN (base_inside hN)

theorem exact_record (h : Inside N x) : record hN x = point x hN h := by
  rw [record,dif_pos h]

theorem record_length : (record hN x).i.length = N := (record hN x).size.length

theorem record_scale : (record hN x).i.ε = Real.exp (-N) := by
  unfold record
  split <;> rfl

structure Safe (β J N : ℝ) (x : Body) : Prop extends Inside N x where
  bound : |x.1-1| < J*x.2.1^2/(Real.exp (-N))^2
  clock : |2*Real.pi^2/x.2.1^2 * Real.sqrt (G x).det / N - 1| ≤ 2*β/1000
  small : ‖kinetic x‖ ≤ 1/Real.sqrt N

theorem values (h : Inside N x) :
    (record hN x).c = x.1 ∧ (record hN x).g = x.2.1 ∧ (record hN x).G = G x := by
  rw [exact_record hN x h]
  exact ⟨rfl,g x hN h,rfl⟩

theorem clock_eq (h : Inside N x) :
    (record hN x).i.y = 2*Real.pi^2/x.2.1^2 := by
  have he := (record hN x).i.reciprocal
  change (record hN x).i.y = 2*Real.pi^2*((record hN x).g⁻¹)^2 at he
  rw [he,(values hN x h).2.1,inv_pow,div_eq_mul_inv]

theorem principal (h : Safe β J N x) (hn : 256 ≤ N) : Seed.Principal (record hN x).kinetic := by
  apply Seed.recorded_principal
  rw [(values hN x h.toInside).2.2]
  apply cube
  exact h.small.trans (one_div_le_one_div_of_le (by norm_num)
    (Real.le_sqrt_of_sq_le (by linarith)))

variable {f : ℝ → Body} {D : Set ℝ}
theorem moving (hf : ContinuousOn f D) (hs : ∀ z ∈ D, Inside N (f z)) :
    ContinuousOn (fun z => (record hN (f z)).c) D ∧
    ContinuousOn (fun z => (record hN (f z)).g) D ∧
    ∀ i j, ContinuousOn (fun z => (record hN (f z)).G i j) D := by
  refine ⟨hf.fst.congr (fun z hz => (values hN _ (hs z hz)).1),
    hf.snd.fst.congr (fun z hz => (values hN _ (hs z hz)).2.1),?_⟩
  intro i j
  refine ((continuous_G i j).comp_continuousOn hf).congr ?_
  intro z hz
  exact congrArg (fun M : KineticMatrix => M i j) (values hN _ (hs z hz)).2.2

end Critical.Trajectory.Body
