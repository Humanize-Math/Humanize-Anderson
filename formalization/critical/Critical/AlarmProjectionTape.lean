import Critical.AlarmProjectionShift

/-! Joint stationarity of every retained entry in the projection
family, by replaying the complete finite tape. Centering commutes
with this common translation, even for an arbitrary observation site. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

section Joint
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (j : ℕ)

theorem tape_entries {V : Space Ω → UnitTorusOperator}
    (T : Tape j → UnitTorusOperator) (hm : ∀ f, Measurable (fun u => T u f))
    (hv : ∀ z, V z = T (m.data W φ i r j z))
    (hc : ∀ x u f, T (move x u) (torusTranslationIsometry x f) =
      torusTranslationIsometry x (T u f))
    (t : ℝ) (x : UnitTorus) (F G : ℕ → UnitTorusL2) :
    IdentDistrib (fun z k => t*(⟪F k,V z (G k)⟫_ℂ).re)
      (fun z k => t*(⟪torusTranslationIsometry x (F k),
        V z (torusTranslationIsometry x (G k))⟫_ℂ).re)
      (supply P) (supply P) := by
  let D := m.data W φ i r j
  let μ := (supply P).map D
  have pl : MeasurePreserving D (supply P) μ := ⟨m.data_measurable W φ i r j,rfl⟩
  have pr : MeasurePreserving (move x ∘ D) (supply P) μ :=
    (tape_preserving W φ i m r j x).comp pl
  have h : IdentDistrib (move x ∘ D) D (supply P) (supply P) :=
    ⟨pr.measurable.aemeasurable,pl.measurable.aemeasurable,pr.map_eq.trans pl.map_eq.symm⟩
  let Y (u : Tape j) (k : ℕ) := t*(⟪torusTranslationIsometry x (F k),
    T u (torusTranslationIsometry x (G k))⟫_ℂ).re
  have hy : Measurable Y :=
    measurable_pi_lambda _ fun k => measurable_const.mul
      (Complex.continuous_re.measurable.comp
        ((innerSL ℂ (torusTranslationIsometry x (F k))).measurable.comp (hm _)))
  have he : (fun z k => t*(⟪F k,V z (G k)⟫_ℂ).re) = Y ∘ (move x ∘ D) := by
    funext z k
    simp only [Function.comp_apply,Y,hc,LinearIsometryEquiv.inner_map_map,hv,D]
  rw [he,funext hv]
  exact h.comp hy

end Joint

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {p : Course (Space Ω) m} {scope : Course (Space Ω) m → Prop}

theorem Course.Origin.entries (h : p.Origin W φ L B) (hm : MovingProbes m)
    (j : ℕ) (hj : j < p.r.k) {w : ℝ} (hw : 0 < w)
    (hl : p.r.t j ≤ w^2) (hu : w^2 ≤ p.r.t (j+1))
    (b : ∀ z, Stage p.a ((p.pre j).A z) (w^2) (10*q.setup.δ))
    (t : ℝ) (x : UnitTorus) (F G : ℕ → UnitTorusL2) :
    let U (z : Space Ω) := (p.pre j).V z
    let V (z : Space Ω) := -U z + U z * (b z).R * U z
    IdentDistrib (fun z k => t*(⟪F k,V z (G k)⟫_ℂ).re)
      (fun z k => t*(⟪torusTranslationIsometry x (F k),
        V z (torusTranslationIsometry x (G k))⟫_ℂ).re)
      (supply P) (supply P) := by
  obtain ⟨N,i,c,ξ,H,hG,hn,r,fit,start,hp,hc,_,rfl⟩ := h
  intro U V
  let d := matrixKinetic H hG
  let a := matrixHeat H hG
  obtain ⟨T,hT,_,_⟩ := snapshots i m r B c hn j hG fit start.good hp
    (base_clipped i B c d j start.hl start.hb hc) hj hw hl hu
  have hmeas : ∀ f, Measurable (fun u => (T u).effective f) :=
    snapshot_measurable (m.startAt i r B c d a hn j j) T (m.base_ref i r B c d a hn j j) hT
  refine tape_entries W φ i m r j (V := V) (fun u => (T u).effective) hmeas
    (fun z => snapshot_match i m r B c hn j W φ T hT z (b z)) ?_ t x F G
  intro z u f
  refine Medium.shift (p := T u) (q := T (move z u)) (transport_matrix hG z) ?_ f
  intro g
  rw [hT,hT]
  exact (hm.replay r a hn j i B c d z u (transport_matrix hG z) j).1 g

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained} {M : ℝ}

theorem Signs.shifted (d : Signs v M step) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hm : MovingProbes m) (n : ℕ) : IdentDistrib (d.X n) (d.siteX n)
      (law P : Measure (Space Ω)) (law P : Measure (Space Ω)) := by
  let b := step n
  exact joint_center ((hr n).entries hm b.k (b.prior.trans_lt (v n).inside)
    (mul_pos (Real.rpow_pos_of_pos (v n).p.i.length_pos _) (v n).radius_pos) b.start b.next.le
      b.stage (v n).time (v n).site.z (d.F n) (d.G n))

end Critical.Shield.Alarm

