import Critical.MaskProbeShift

/-! The finite signed permutation group on the four axes, acting both on
Euclidean profiles and on the corresponding periodic profiles. -/

noncomputable section
namespace Critical.Shield.Pulse
open PAM4D FixedMass MeasureTheory Filter
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

abbrev Axes := Equiv.Perm (Fin 4) × (Fin 4 → Bool)

namespace Axes
variable (s r : Axes) {A : Type*}

def act [Neg A] (x : Fin 4 → A) (i : Fin 4) : A := if s.2 i then - x (s.1 i) else x (s.1 i)

def back : Axes := (s.1.symm,fun i => s.2 (s.1.symm i))

def compose : Axes := (s.1.trans r.1,fun i => xor (s.2 i) (r.2 (s.1 i)))

theorem compose_act [InvolutiveNeg A] (x : Fin 4 → A) :
    (s.compose r).act x = s.act (r.act x) := by
  funext i
  simp only [compose,act,Equiv.trans_apply]
  cases s.2 i <;> cases r.2 (s.1 i) <;> simp

theorem back_act [InvolutiveNeg A] (x : Fin 4 → A) : s.back.act (s.act x) = x := by
  funext i
  simp only [back,act,Equiv.apply_symm_apply]
  cases s.2 (s.1.symm i) <;> simp

theorem act_back [InvolutiveNeg A] (x : Fin 4 → A) : s.act (s.back.act x) = x := by
  funext i
  simp only [back,act,Equiv.symm_apply_apply]
  cases s.2 i <;> simp

def equiv (A : Type*) [InvolutiveNeg A] : Equiv.Perm (Fin 4 → A) :=
  ⟨s.act,s.back.act,s.back_act,s.act_back⟩

theorem act_add [AddCommGroup A] (x y : Fin 4 → A) :
    s.act (x+y) = s.act x + s.act y := by
  funext i
  simp only [act,Pi.add_apply]
  cases s.2 i <;> simp [add_comm]

theorem act_sub [AddCommGroup A] (x y : Fin 4 → A) :
    s.act (x-y) = s.act x - s.act y := by
  funext i
  simp only [act,Pi.sub_apply]
  cases s.2 i <;> simp [sub_eq_add_neg,add_comm]

theorem act_smul (t : ℝ) (x : E) : s.act (t • x) = t • s.act x := by
  funext i
  simp only [act,Pi.smul_apply]
  cases s.2 i <;> simp

theorem act_grid (k : Grid 4) : s.act (gridPoint 1 k) = gridPoint 1 (s.act k) := by
  funext i
  simp only [act,gridPoint]
  cases s.2 i <;> simp

theorem act_proj (x : E) : s.act (torusProjection4 1 x) = torusProjection4 1 (s.act x) := by
  funext i
  simp only [act,torusProjection4]
  cases s.2 i <;> simp

theorem act_norm (x : E) : ‖s.act x‖ = ‖x‖ := by
  have h (r : Axes) (u : E) : ‖r.act u‖ ≤ ‖u‖ := by
    rw [pi_norm_le_iff_of_nonempty]
    intro i
    simp only [act]
    cases r.2 i <;> simpa using (norm_le_pi_norm u (r.1 i))
  refine le_antisymm (h s x) ?_
  simpa only [s.back_act] using h s.back (s.act x)

theorem act_sq (x : E) : squareSum (s.act x) = squareSum x := by
  rw [squareSum,squareSum,← Equiv.sum_comp s.1 (fun j => (x j)^2)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [act]
  cases s.2 i <;> simp

theorem act_smooth : ContDiff ℝ ∞ (s.act (A := ℝ)) := by
  apply contDiff_pi.mpr
  intro i
  simp only [act]
  have h : ContDiff ℝ ∞ (fun x : E => x (s.1 i)) :=
    contDiff_pi.mp (contDiff_id : ContDiff ℝ ∞ (id : E → E)) (s.1 i)
  cases s.2 i
  · exact h
  · exact h.neg

theorem act_preserving [AddCommGroup A] [MeasureSpace A] [MeasurableNeg A]
    [SigmaFinite (volume : Measure A)] [(volume : Measure A).IsNegInvariant] :
    MeasurePreserving (s.act (A := A)) volume volume := by
  have hπ : MeasurePreserving (fun x : Fin 4 → A => fun i => x (s.1 i)) volume volume := by
    have hh := (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => A) s.1).symm _
    convert hh using 1
  let f (i : Fin 4) (x : A) := if s.2 i then -x else x
  have hf (i : Fin 4) : MeasurePreserving (f i) volume volume := by
    unfold f
    cases s.2 i
    · exact MeasurePreserving.id _
    · exact Measure.measurePreserving_neg _
  exact (volume_preserving_pi hf).comp hπ

def pull : UnitTorusL2 →ₗᵢ[ℂ] UnitTorusL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ s.act (s.act_preserving (A := AddCircle (1 : ℝ)))

theorem pull_coe (f : UnitTorusL2) : ⇑(s.pull f) =ᵐ[volume] fun y => f (s.act y) :=
  Lp.coeFn_compMeasurePreserving f s.act_preserving

end Axes

variable (v : Pulse) (s : Axes)

def permute : Pulse where
  p x := v.p (s.act x)
  smooth := v.smooth.comp s.act_smooth
  δ := v.δ
  radius := v.radius
  support x hx := v.support _ (by rwa [s.act_norm])
  nonzero := by
    obtain ⟨x,hx⟩ := v.nonzero
    exact ⟨s.back.act x,by rwa [s.act_back]⟩
  γ := v.γ
  time := v.time

theorem permute_scaled (w : ℝ) (x : E) :
    (v.permute s).scaled w x = v.scaled w (s.act x) := by
  simp only [scaled,permute,s.act_smul]

theorem permute_periodized {w : ℝ} (hw : 0 < w) :
    (v.permute s).periodized hw = s.pull (v.periodized hw) := by
  apply Lp.ext
  filter_upwards [(v.permute s).periodized_coe hw,s.pull_coe (v.periodized hw),
    s.act_preserving.quasiMeasurePreserving.ae (v.periodized_coe hw)] with z hz hp hh
  rw [hz,hp,hh,torusRealMollifier_cast,torusRealMollifier_cast]
  obtain ⟨x,rfl⟩ : ∃ x, torusProjection4 1 x = z := ⟨_,torusProjection4_representative 1 z⟩
  rw [s.act_proj,torusPeriodizedMollifier_projection,torusPeriodizedMollifier_projection]
  unfold mollifierPeriodize
  rw [← (s.equiv ℤ).tsum_eq (f := fun k => (v.scaled w (s.act x + gridPoint 1 k) : ℂ))]
  apply tsum_congr
  intro k
  change ((v.permute s).scaled w (x + gridPoint 1 k) : ℂ) =
    (v.scaled w (s.act x + gridPoint 1 (s.act k)) : ℂ)
  rw [v.permute_scaled,s.act_add,s.act_grid]

end Critical.Shield.Pulse
