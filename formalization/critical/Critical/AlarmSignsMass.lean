import Critical.AlarmSigns

/-! Block statistics using the actual accumulated clock costs.
The costs need only vanish after rescaling, with no prescribed rate. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope} {M J : ℝ}
variable {step : ∀ n, (b n).Retained}

namespace Signs
variable (d : Signs b M step)

theorem sums_mass (hr : ∀ n, (b n).p.Origin W φ L B)
    (hp : MovingProbes m) (hl : Tendsto (length b) atTop atTop)
    (hm : Tendsto (margin b) atTop (𝓝 M)) (hM : 0 < M) (hc₀ : MassData step)
    (T : Finset ℕ) (r : T → ℚ) :
    Nonempty (Screened (fun _ => (law P : Measure (Space Ω)))
      (fun n z => ∑ i : T, (r i : ℝ) * d.X n z i) (length b) (variance M)
      (‖∑ i : T, (r i : ℝ) • d.f₀ i‖^2)) := by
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
  obtain ⟨htest,A,hA,hCtrl⟩ := Endpoint.control d.f d.g (fun n => (b n).radius_pos) T r hper
  let ψ (n : ℕ) := physicalCoarseTensorTest (fun i : T => (r i : ℝ))
    (fun i => (d.f i).window (b n).radius_pos n) (fun i => (d.g i).window (b n).radius_pos n)
  let a : WideData (law P : Measure (Space Ω)) (fun n => (step n).effective)
      (length b) ψ (variance M) (‖∑ i : T, (r i : ℝ) • d.f₀ i‖^2) :=
    ⟨fun n => d.α n*(b n).cut,ht,fun n => Classical.choice
      ((step n).physical_kernel (hr n) hp (ht n)),fun n => (b n).radius,
      fun n => (b n).radius_pos,A,H,⟨hA,hH⟩,ha,htest,hCtrl.mono (fun _ hv => hv.2.2),hD⟩
  have ht' : Nonempty (WideTiles a) := by
    refine ⟨⟨φ,C,A,⟨hC,hA⟩,?_,hCtrl.mono (fun _ hv => hv.2.1),
      hCtrl.mono (fun _ hv => hv.1),?_⟩⟩
    · exact (hper.eventually_ge_atTop (1:ℝ)).mono fun n hn =>
        (one_le_div (b n).radius_pos).mp hn
    · exact hc.mono fun n hn => (step n).patches hn (ψ n)
  have heq : (fun n z => ∑ i : T, (r i : ℝ)*d.X n z i) = a.value := by
    funext n
    exact (step n).tensor (hpos n) (.of_forall (hU n)) (ht n)
      (fun i : T => (r i : ℝ))
      (fun i => (d.f i).window (b n).radius_pos n) (fun i => (d.g i).window (b n).radius_pos n)
  rw [heq]
  exact (Classical.choice ht').screened hl hu

def statistics_mass (hr : ∀ n, (b n).p.Origin W φ L B)
    (hp : MovingProbes m) (hl : Tendsto (length b) atTop atTop)
    (hm : Tendsto (margin b) atTop (𝓝 M)) (hM : 0 < M) (hc : MassData step) :
    Statistics (fun _ => (law P : Measure (Space Ω))) (observations b) M :=
  screenedProjections (μ := fun _ => (law P : Measure (Space Ω))) hl hm hM d.f₀ d.X
    (fun T r => Classical.choice (d.sums_mass hr hp hl hm hM hc T r)) d.bad d.negligible

end Signs
end Critical.Shield.Alarm



