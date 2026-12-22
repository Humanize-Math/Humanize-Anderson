import Critical.AlarmTalenti
import FixedMass.Talenti
import FixedMass.RareUnscreenedWeakUniqueness
import FixedMass.RareFormComparison
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The form domain on Euclidean four-space as the closed graph of
the weak gradient. The value coordinate is indexed by none. -/
noncomputable section
namespace Critical.Form
open FixedMass PAM4D MeasureTheory Filter Set
open scoped InnerProductSpace Topology ContDiff
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 2400

abbrev X := Coordinates 4
abbrev H := EuclideanRealL2
abbrev Op := H →L[ℝ] H
abbrev G := PiLp 2 (fun _ : Option (Fin 4) => H)
def Der (i : Fin 4) (f : X → ℝ) (x : X) := fderiv ℝ f x (Pi.single i 1)

theorem der_mem {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (i : Fin 4) : MemLp (Der i f) 2 volume :=
  ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hs.fderiv_apply (𝕜 := ℝ) (Pi.single i 1))

theorem weak_iff (z : G) :
    hasWeakGradient4 (z none) (fun i => z (some i)) ↔
      ∀ i (f : X → ℝ) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f),
        ⟪(der_mem hf hs i).toLp _,z none⟫_ℝ =
          -⟪(hf.continuous.memLp_of_hasCompactSupport hs).toLp f,z (some i)⟫_ℝ := by
  simp only [hasWeakGradient4,← rareL2_test_pairing,Der]

def graph : Submodule ℝ G where
  carrier := {z | hasWeakGradient4 (z none) (fun i => z (some i))}
  zero_mem' := by
    refine (weak_iff 0).2 ?_
    intro i f hf hs
    simp
  add_mem' := by
    intro x y hx hy
    refine (weak_iff _).2 ?_
    intro i f hf hs
    simp only [PiLp.add_apply,inner_add_right,(weak_iff x).1 hx i f hf hs,
      (weak_iff y).1 hy i f hf hs,neg_add]
  smul_mem' := by
    intro c x hx
    refine (weak_iff _).2 ?_
    intro i f hf hs
    simp only [PiLp.smul_apply,real_inner_smul_right,(weak_iff x).1 hx i f hf hs,mul_neg]

theorem graph_closed : IsClosed (graph : Set G) := by
  change IsClosed {z : G | hasWeakGradient4 (z none) (fun i => z (some i))}
  simp only [weak_iff,setOf_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun f =>
    isClosed_iInter fun hf => isClosed_iInter fun hs => ?_
  have cont (k : Option (Fin 4)) : Continuous (fun z : G => z k) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Option (Fin 4) => H) k).continuous
  exact isClosed_eq (continuous_const.inner (cont none)) (continuous_const.inner (cont (some i))).neg

abbrev V := ↥graph

instance ambient_complete : CompleteSpace G := by
  let e : G ≃L[ℝ] (Option (Fin 4) → H) := PiLp.continuousLinearEquiv 2 ℝ _
  let u : G ≃ᵤ (Option (Fin 4) → H) := ⟨e.toEquiv,e.toContinuousLinearMap.uniformContinuous,
    e.symm.toContinuousLinearMap.uniformContinuous⟩
  exact u.completeSpace_iff.mpr inferInstance

instance graph_complete : CompleteSpace V := graph_closed.completeSpace_coe

def value : V →L[ℝ] H := (PiLp.proj 2 (fun _ : Option (Fin 4) => H) none).comp graph.subtypeL
def grad (i : Fin 4) : V →L[ℝ] H :=
  (PiLp.proj 2 (fun _ : Option (Fin 4) => H) (some i)).comp graph.subtypeL

theorem weak (x : V) : hasWeakGradient4 (value x) (fun i => grad i x) := x.property
theorem four (x : V) : MemLp (⇑(value x)) 4 volume :=
  (talenti_sharp_sobolev_four (value x) (fun i => grad i x)
    (Lp.memLp _) (fun i => Lp.memLp (grad i x)) (weak x)).1

theorem pairing (u v : H) : ⟪u,v⟫_ℝ = ∫ x, u x * v x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  exact .of_forall fun x => (show v x * u x = u x * v x from mul_comm _ _)

theorem square (u : H) : (∫ x, (u x)^2) = ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq,pairing]
  simp only [sq]

theorem norm_sq (x : V) :
    ‖x‖^2 = ‖value x‖^2 + gradientEnergy4 (fun i => grad i x) := by
  change ‖(x : G)‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  simp only [gradientEnergy4,square]
  rfl


def sectionOf (u : H) (du : Fin 4 → H) (h : hasWeakGradient4 u (fun i => du i)) : V :=
  ⟨(fun k : Option (Fin 4) => k.elim u du : G),h⟩

theorem grad_sq (x : V) :
    gradientEnergy4 (fun i => grad i x) = ∑ i, ⟪grad i x,grad i x⟫_ℝ := by
  simp only [gradientEnergy4,square,real_inner_self_eq_norm_sq]

theorem grad_nonneg (x : V) : 0 ≤ gradientEnergy4 (fun i => grad i x) := by
  simp only [grad_sq,real_inner_self_eq_norm_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _


end Critical.Form