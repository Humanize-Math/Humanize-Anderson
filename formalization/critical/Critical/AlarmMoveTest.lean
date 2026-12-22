import Critical.AlarmMoveForm
import Critical.AlarmTapeShift
import Critical.ShiftLayers

/-! Equivariance of the complete replay. Random cells are unnecessary
for this identity: a layer passes only its full mask to its successor. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter Readout
open scoped FixedMass InnerProductSpace Topology ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N τ n : ℝ} {s : Setup β} {m : Method s}

def MovingProbes (m : Method s) :=
  ∀ (w : ℝ), 0 < w → ∀ i y z, (m.probes w).p i (y+z) =
    torusTranslationIsometry z ((m.probes w).p i y)

private theorem mask_move {Z : Type} [MeasurableSpace Z] (b : Choice Z)
    (d : Density) {w : ℝ} (hw : 0 < w) (η : Z → C(UnitTorus, ℝ))
    {u v : Z} {z : UnitTorus} (h : ∀ y, b.F v (y+z) = b.F u y)
    (hη : ∀ x, η v x = η u (x-z)) (x : UnitTorus) :
    b.mask d hw η v x = b.mask d hw η u (x-z) := by
  have he : b.smooth d hw v x = b.smooth d hw u (x-z) := by
    unfold Choice.smooth
    conv_rhs => rw [← integral_sub_right_eq_self _ z]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    have hf := h (y-z)
    rw [sub_add_cancel] at hf
    dsimp only [Density.ρ]
    rw [hf,sub_sub_sub_cancel_right]
  simp only [Choice.mask,ContinuousMap.coe_mk,he,hη]

namespace MovingProbes
variable (h : MovingProbes m) (r : Mesh s N τ)
  (a : RealAxis.HeatSymbol) (hn : 0 < n) (j k : ℕ)

include h in
theorem test {Z : Type} [MeasurableSpace Z] (b : Sample Z)
    {u v : Z} {z : UnitTorus} (ht : Transports z (b.A u) (b.A v)) (y : UnitTorus) :
    (m.test r a n k b).F v (y+z) = (m.test r a n k b).F u y := by
  let w := Real.sqrt (r.t (k+1))
  have hr (c : RealAxis.HeatSymbol) : (m.probes w).run b c (r.t (k+1)) (m.C*n*w) v (y+z) =
      (m.probes w).run b c (r.t (k+1)) (m.C*n*w) u y := by
    unfold Probes.run
    apply congrArg score
    funext l
    rw [h w (Real.sqrt_pos.mpr (r.pos _)),ht.reading c (r.pos _)]
  unfold w at hr
  simp only [Method.test,Frozen.guarded,hr,ht.rayleigh (Method.sensorRef s a) (r.pos _)]

include h in
theorem jittered (b : Sample (Tape j)) (z : UnitTorus) (u : Tape j)
    (ht : Transports z (b.A u) (b.A (move z u))) (x : UnitTorus) :
    (m.replay r a j n).m k b (move z u) x = (m.replay r a j n).m k b u (x-z) :=
  mask_move (m.test r a n k b) m.d (Real.sqrt_pos.mpr (r.pos _)) (jitter r j n k)
    (h.test r a (n := n) k b ht) (fun _ => rfl) x

variable (i : Cutoff) (B c : ℝ) (d : Kinetic) (z : UnitTorus) (u : Tape j)
    (hd : Transports z d.D d.D)

private theorem initial (f : UnitTorusL2) :
    (base i B c d j).V (move z u) (torusTranslationIsometry z f) =
      torusTranslationIsometry z ((base i B c d j).V u f) := by
  let F (v : Tape j) := initialEffectivePotential B i.strength i.ε (c-1) (v 0)
  have he : F (move z u) = torusTranslateOperator z (F u) := by
    unfold F initialEffectivePotential
    rw [torusTranslateOperator_multiplication]
    rfl
  change (-F (move z u)) (torusTranslationIsometry z f) =
    torusTranslationIsometry z ((-F u) f)
  rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,he,
    torusTranslateOperator_apply,LinearIsometryEquiv.symm_apply_apply,map_neg]

include h hd in
theorem replay (k : ℕ) :
    let b := m.startAt i r B c d a hn j k
    (∀ f, b.V (move z u) (torusTranslationIsometry z f) =
      torusTranslationIsometry z (b.V u f)) ∧ Transports z (b.A u) (b.A (move z u)) := by
  induction k with
  | zero =>
    refine ⟨initial j i B c d z u,fun f => ?_⟩
    change d.D (relocate z f) + (base i B c d j).V (move z u) (relocate z f) =
      torusTranslationIsometry z (d.D f + (base i B c d j).V u f)
    rw [hd f,relocate_coe,initial,map_add]
  | succ k ih =>
    let T := m.replay r a j n
    let l := m.staged i r B c d a hn j k
    let b := m.startAt i r B c d a hn j k
    let e : Cells.Mask (r.tiles k).n := fun _ => true
    have hc (v : Tape j) : l.K e v = Screen.multiplication (T.m k b v) :=
      T.change r hn (base i B c d j) k v
    have hm : l.K e (move z u) = torusTranslateOperator z (l.K e u) := by
      rw [hc,hc]
      exact ShortTest.ShiftLayers.mask z (h.jittered (n := n) r a j k b z u ih.2)
    have hU := ShortTest.ShiftLayers.correction_apply l z (χ_shift (r.t (k+1)) z) hm
    refine ⟨fun f => ?_,fun f => ?_⟩
    · change b.V (move z u) (torusTranslationIsometry z f) +
        l.U e (move z u) (torusTranslationIsometry z f) =
        torusTranslationIsometry z (b.V u f + l.U e u f)
      exact (congrArg₂ (· + ·) (ih.1 f) (hU f)).trans (map_add _ _ _).symm
    · have he (v : Tape j) (g : UnitTorusDomain) :
          (m.startAt i r B c d a hn j (k+1)).A v g = b.A v g + l.U e v g :=
        (add_assoc _ _ _).symm
      rw [he,he,ih.2 f,relocate_coe,map_add]
      exact congrArg (_ + ·) (hU f)

end MovingProbes
end Critical.Shield.Alarm

