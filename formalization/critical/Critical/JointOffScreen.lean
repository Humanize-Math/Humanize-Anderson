import Critical.JointOffTensor
import Critical.AlarmProjectionTape

/-! Quadratic log-Laplace control survives deleting the near endpoint.
The covariance mass and the physical patches are those of the original
field. The diagonal mass of the deleted term tends to zero. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

def pair (f g : C(UnitTorus,ℝ)) : Test :=
  ⟨fun p => f p.1*g p.2,by fun_prop⟩

def windows {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (f g : ℕ → Endpoint) (j n : ℕ) :=
  pair ((f j).window (hr n) n) ((g j).window (hr n) n)

structure Controlled (ψ : ℕ → Test) (r : ℕ → ℝ) (D B : ℝ) : Prop where
  positive : 0 ≤ B
  mass : Tendsto (fun n => Kernel.datum (ψ n)) atTop (𝓝 D)
  bound : ∀ᶠ n in atTop, ‖ψ n‖ ≤ B/(r n)^2
  point : ∀ᶠ n in atTop, ∀ x y, ‖ψ n (x,y)‖ ≤ (B/(r n)^2)*coarsePolynomialWeight (r n) x
  osc : ∀ᶠ n in atTop, ∀ z : Fin 3 → UnitTorus,
    (∫ x, errorFn (ψ n) z x) ≤ (B/r n) * uvVertexDiameter (Fin.cons 0 z)

theorem control {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hp : Tendsto (fun n => 1/r n) atTop atTop)
    (f g : ℕ → Endpoint) (j : ℕ) :
    ∃ B, Controlled (windows hr f g j) r (‖Endpoint.target (f j) (g j)‖^2) B := by
  let T : Finset ℕ := {j}
  letI : Unique T := ⟨⟨⟨j,by simp [T]⟩⟩,fun i => Subtype.ext (Finset.mem_singleton.mp i.property)⟩
  let q := fun _ : T => (1:ℚ)
  obtain ⟨he,B,hB,h⟩ := Endpoint.control f g hr T q hp
  have hh (n : ℕ) : Endpoint.tensor f g hr T q n = windows hr f g j n := by
    ext x
    simp only [windows,pair,Endpoint.tensor,physicalCoarseTensorTest,ContinuousMap.coe_mk,
      Fintype.sum_unique,q,Rat.cast_one,one_mul]
    rfl
  simp only [hh,Fintype.sum_unique,q,Rat.cast_one,one_smul] at he h
  exact ⟨B,hB,he,h.mono (fun _ hv => hv.2.1),h.mono (fun _ hv => hv.1),
    h.mono (fun _ hv => hv.2.2)⟩

theorem Controlled.removed {ψ : ℕ → Test} {r κ : ℕ → ℝ} {D B : ℝ}
    (h : Controlled ψ r D B) (hr : ∀ n, 0 < r n)
    (hk : ∀ n, 0 < κ n) (ht : Tendsto κ atTop (𝓝 0)) (y : ℕ → UnitTorus) :
    Controlled (fun n => OffBall.removed (κ n*r n) (y n) (ψ n)) r 0 (B+8^4*B^2) := by
  have hB := h.positive
  have hm := (((ht.const_mul 8).pow 4).mul_const (B^2))
  simp only [mul_zero,zero_pow (by decide : 4 ≠ 0),zero_mul] at hm
  have hc : B ≤ B + 8^4*B^2 := le_add_of_nonneg_right (by positivity)
  have he (n) := div_le_div_of_nonneg_right hc (sq_nonneg (r n))
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ hm
    exact h.bound.mono fun n hn => removed_data (hk n) (hr n) (y n) (ψ n) hn
  · exact h.bound.mono fun n hn => (removed_norm _ _ _).trans (hn.trans (he n))
  · filter_upwards [h.point] with n hn
    intro x z
    refine (removed_point _ _ _ _).trans ((hn x z).trans (mul_le_mul_of_nonneg_right (he n) ?_))
    unfold coarsePolynomialWeight
    have := hr n
    positivity
  · filter_upwards [h.bound,h.osc,ht.eventually (gt_mem_nhds zero_lt_one)] with n hn ho ht'
    exact fun z => error_integral (hr n) (hk n) ht'.le (y n) (ψ n) z hn (ho z)

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope} {M : ℝ}
  {step : ∀ n, (b n).Retained}

def signal (d : Signs b M step) (ψ : ℕ → Test) (n : ℕ) :=
  centeredKernelStatistic (supply P) (physicalFullKernelCellPairing
    (mul_pos (d.pos n) (b n).positive) (step n).effective (ψ n) univ)

theorem screened (d : Signs b M step) (hr : ∀ n, (b n).p.Origin W φ L B)
    (hp : MovingProbes m) (hl : Tendsto (length b) atTop atTop)
    (hm : Tendsto (margin b) atTop (𝓝 M)) (hM : 0 < M) (hc₀ : MassData step)
    {ψ : ℕ → Test} {D A : ℝ} (hψ : Controlled ψ (fun n => (b n).radius) D A) :
    Nonempty (Screened (fun _ => supply P) (signal d ψ) (length b) (variance M) D) := by
  obtain ⟨α,hα,hα'⟩ := d.limit
  have he : ∀ᶠ n in atTop, d.α n ∈ Set.Icc (α/2) (2*α) :=
    hα'.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨C,hC,h⟩ := physical_patches_interval W φ m L B hα
  let ht n := mul_pos (d.pos n) (b n).positive
  have hd : DiagonalTail (α/2) (2*α) := diagonal_tail (half_pos hα) (2*α)
  obtain ⟨H,hH,hD⟩ := Visit.Retained.uniform step hr hp hl d.pos hα hα' hd
  have hU (n : ℕ) := (hr n).bounded _ ((step n).prior.trans (b n).inside.le)
  have hc : ∀ᶠ n in atTop, (b n).p.Covered P (d.pos n) C := by
    filter_upwards [hl.eventually h,he] with n hn hen
    suffices ∀ p : Course (Space Ω) m, p.Origin W φ L B → length b n = p.i.length →
        p.Covered P (d.pos n) C from this _ (hr n) rfl
    rintro p ⟨N,i,c,x,G,hG,hs,r,fit,start,hd,hm,_,rfl⟩ hi
    exact hn (x := x) hG hs r fit start hd hm hi (d.pos n) hen
  have hz : ∀ᵐ z ∂(law P : Measure (Space Ω)), True := .of_forall fun _ => trivial
  obtain ⟨z,_⟩ := hz.exists
  have ha := Visit.Retained.mass step hr hl hm hM hc₀
  let U (n : ℕ) := q.setup.potential/micro L B (b n).p.i
  have hpos (n : ℕ) : 0 ≤ U n := (norm_nonneg _).trans (hU n z)
  have hu : ∀ n, ∃ E : ℝ, ∀ z, ‖(step n).effective z‖ ≤ E :=
    fun n => ⟨_,fun w => (step n).effective_norm (hpos n) w (hU n w)⟩
  have hper := Visit.period hl (fun n => (hr n).high)
  let a : WideData (supply P) (fun n => (step n).effective)
      (length b) ψ (variance M) D :=
    ⟨fun n => d.α n*(b n).cut,ht,fun n => Classical.choice
      ((step n).physical_kernel (hr n) hp (ht n)),fun n => (b n).radius,
      fun n => (b n).radius_pos,A,H,⟨hψ.positive,hH⟩,ha,hψ.mass,hψ.osc,hD⟩
  let w : WideTiles a :=
    ⟨φ,C,A,⟨hC,hψ.positive⟩,(hper.eventually_ge_atTop (1:ℝ)).mono fun n hn =>
      (one_le_div (b n).radius_pos).mp hn,hψ.bound,hψ.point,
      hc.mono fun n hn => (step n).patches hn (ψ n)⟩
  exact w.screened hl hu

end Critical.Shield.Alarm.OffBall
