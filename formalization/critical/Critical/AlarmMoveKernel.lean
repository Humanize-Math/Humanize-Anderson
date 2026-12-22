import Critical.AlarmStationary
import Critical.AlarmMoveTest
import Critical.AlarmOrigin
import Critical.AlarmPhysicalPatches

/-! The kernel hypotheses on the actual prefix. The clipping, real
structure, deterministic bounds and translation law of the second
cumulant are consequences of the physical construction. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter Readout
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

theorem Medium.shift {a : RealAxis.HeatSymbol} {d : Kinetic} {t δ : ℝ} {p q : Medium a d t δ}
    {z : UnitTorus} (hd : Transports z d.D d.D)
    (hu : ∀ f, q.U (torusTranslationIsometry z f) = torusTranslationIsometry z (p.U f))
    (f : UnitTorusL2) :
    q.effective (torusTranslationIsometry z f) = torusTranslationIsometry z (p.effective f) := by
  have he (g : UnitTorusL2) :
      q.step.R (torusTranslationIsometry z g) = torusTranslationIsometry z (p.step.R g) := by
    let u : UnitTorusDomain := ⟨p.step.R g,p.step.eqn.inDomain _⟩
    have hh : Local.op a (d.D + p.U.toLinearMap.comp UnitTorusDomain.subtype) t u = g :=
      p.step.eqn.apply_inverse g
    have ht : Local.op a (d.D + q.U.toLinearMap.comp UnitTorusDomain.subtype) t (relocate z u) =
        torusTranslationIsometry z g := by
      conv_rhs => rw [← hh]
      change d.D (relocate z u) + q.U (relocate z u) + Screen.corr a t (relocate z u) =
        torusTranslationIsometry z (d.D u + p.U u + Screen.corr a t u)
      rw [hd u,relocate_coe,hu,transport_corr a z p.step.pos,map_add,map_add]
    exact (congrArg q.step.R ht.symm).trans
      ((q.step.eqn.inverse_apply _).trans (relocate_coe z u))
  simp only [effective,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,hu,he,map_add,map_neg]

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {p : Course (Space Ω) m} {valid : Course (Space Ω) m → Prop}

theorem Course.Origin.stationary (h : p.Origin W φ L B) (hm : MovingProbes m)
    (j : ℕ) (hj : j < p.r.k) {w : ℝ} (hw : 0 < w)
    (hl : p.r.t j ≤ w^2) (hu : w^2 ≤ p.r.t (j+1))
    (b : ∀ z, Stage p.a ((p.pre j).A z) (w^2) (10*q.setup.δ))
    {t : ℝ} (ht : 0 < t) (x : UnitTorus) (y : Fin 2 × Bool → UnitTorus) :
    let U (z : Space Ω) := (p.pre j).V z
    let V (z : Space Ω) := -U z + U z * (b z).R * U z
    physicalHeatCumulant (supply P) ht (fun _ : Fin 2 => V) ((x + ·) ∘ y) =
      physicalHeatCumulant (supply P) ht (fun _ : Fin 2 => V) y := by
  obtain ⟨N,i,c,ξ,G,hG,hn,r,fit,start,hp,hc,_,rfl⟩ := h
  intro U V
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  obtain ⟨T,hT,_,_⟩ := snapshots i m r B c hn j hG fit start.good hp
    (base_clipped i B c d j start.hl start.hb hc) hj hw hl hu
  have hmeas : ∀ f, Measurable (fun u => (T u).effective f) :=
    snapshot_measurable (m.startAt i r B c d a hn j j) T (m.base_ref i r B c d a hn j j) hT
  refine tape_stationary W φ i m r j (V := V) (fun u => (T u).effective) hmeas
    (fun z => snapshot_match i m r B c hn j W φ T hT z (b z)) ?_ ht x y
  intro z u f
  refine Medium.shift (p := T u) (q := T (move z u)) (transport_matrix hG z) ?_ f
  intro g
  rw [hT,hT]
  exact (hm.replay r a hn j i B c d z u (transport_matrix hG z) j).1 g

theorem Visit.Retained.physical_kernel {v : Visit (law P : Measure (Space Ω)) valid}
    (b : v.Retained) (h : v.p.Origin W φ L B) (hm : MovingProbes m)
    {t : ℝ} (ht : 0 < t) :
    Nonempty (Kernel (law P : Measure (Space Ω)) b.effective ht) := by
  obtain ⟨G,hG,hd,ha⟩ := h.reference b.k
  have hu := h.bounded b.k (b.prior.trans v.inside.le)
  let A := q.setup.potential/micro L B v.p.i
  have hv : ∀ᵐ z ∂(supply P), ‖(v.p.pre b.k).V z‖ ≤ A := .of_forall hu
  obtain ⟨z,hz⟩ := hv.exists
  have hb : 0 ≤ A := (norm_nonneg _).trans hz
  obtain ⟨D,hD,hHeat⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hh : 0 < v.cut := v.positive
  have hs : 0 < q.setup.δ := q.setup.pos
  refine ⟨⟨b.measurable_effective,D*(A+A*(v.cut/(10*q.setup.δ))*A),by positivity,?_,?_,?_⟩⟩
  · exact .of_forall fun u y =>
      (hHeat _ _).trans (mul_le_mul_of_nonneg_left (b.effective_norm hb u (hu u)) hD)
  · refine .of_forall fun u => ?_
    rintro ⟨x,y⟩
    exact physicalHeatSmoothedKernel_real_of_conjugation ht _
      (b.real hG hd ha (h.real _ u)) x y
  · exact h.stationary hm b.k (b.prior.trans_lt v.inside)
      (mul_pos (Real.rpow_pos_of_pos v.p.i.length_pos _) v.radius_pos) b.start b.next.le b.stage ht

end Critical.Shield.Alarm

