import Critical.AlarmFluxLocal

/-! The two-point marked observable at an arbitrary logarithmic
time can be evaluated from the existing tape without new samples. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Decay Collar

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ D H c : ℝ} {ht : 0 < t}
  {x y z : UnitTorus} {j : ℕ}


local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

theorem product_measurable {Z : Type} [MeasurableSpace Z] {s : ℝ} (b : Sample Z)
    (p : Z → Medium a d s δ) (hd : b.ref = d) (he : ∀ z, (p z).U = b.V z)
    (u : UnitTorusL2) : Measurable (fun z => product (p z) u) := by
  let R (z : Z) := (p z).step.R
  have hr : Measurable R := b.inverse_measurable (Screen.corr a s)
    (fun z => snapshot_inverse b (p z) hd (he z))
  have hm := measurable_operator_apply_random R
    (fun x => hr.apply_continuousLinearMap x) (b.meas u)
  have hn := measurable_const (a := u) |>.sub hm
  have hh := measurable_operator_apply_random R
    (fun x => hr.apply_continuousLinearMap x) hn
  simp only [product,he,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.one_apply]
  exact hn.sub (measurable_operator_apply_random b.V b.meas hh)

variable {β : ℝ} {s : Seed.Setup β} (m : Method s) {α : ℝ}

theorem snapshots_local (h : m.Profiles) (hα : 0 < α) (σ : ℝ) :
    ∃ H γ : ℝ, 0 ≤ H ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {L B c : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i))
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      N ≤ i.length → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
      Seed.Principal (matrixKinetic G hG) → ∀ j < r.k, ∀ {w : ℝ}, 0 < w →
        r.t j ≤ w^2 → w^2 ≤ r.t (j+1) →
        ∀ {t : ℝ} (ht : 0 < t), α*w^2 ≤ t → t ≤ σ*w^2 → 4*t ≤ 1 →
          let a := matrixHeat G hG
          let d := matrixKinetic G hG
          let Q := m.startAt i r B c d a hn j j
          ∃ p : Tape j → Medium a d (w^2) (10*s.δ),
            (∀ u, (p u).U = Q.V u) ∧ Measurable (Source.joint (fun u => slot ht (p u))) ∧
            Source.Local (fun u => slot ht (p u)) w H γ := by
  obtain ⟨D,H,c₀,_,hH,hc,he⟩ := local_forms h
  have hd : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  have htail : DiagonalTail α σ := diagonal_tail hα σ
  obtain ⟨C,γ,hC,hγ,hbase⟩ := htail.sources hα
  obtain ⟨κ,hκ,hlocal⟩ := matrix_localize hd (by unfold heatCost; positivity : 0 ≤ heatCost)
  obtain ⟨T,ht'⟩ := s.good
  refine ⟨budget D H c₀ κ γ (10*s.δ) C, rate κ γ c₀,
    budget_nn hd hC _ _ _ _ _,rate_pos hκ hγ hc,?_⟩
  filter_upwards [he,fits s m.width.B, fits s (2*Real.pi), eventually_ge_atTop T]
    with N hf hfit hπ hN
  intro L B c i r G hG hn hi hl hb hm hp j hj w hw hw₁ hw₂ t ht h₁ h₂ h₃ a d Q
  have hu : w ≤ 1 := le_of_sq_le_sq (by rw [one_pow]; exact hw₂.trans (r.unit _ hj)) zero_le_one
  have hπ' : 2*Real.pi*w ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hw₂)
      (by positivity : 0 ≤ 2*Real.pi)).trans ((hπ i hi).patch r _ hj)
  have hh := hbase hw hu hπ' ht h₁ h₂ h₃ hG
  obtain ⟨p,hp',_,hcost⟩ := snapshots i m r B c hn j hG (hfit i hi) (ht' N hN i hi) hp
    (base_clipped i B c d j hl hb hm) hj hw hw₁ hw₂
  refine ⟨p,hp',?_,local_slot hh hw hu hd hκ hH.le hc p
    (fun u => hlocal hw hu hπ' hG _ (hcost _)) ?_⟩
  · have hm' := product_measurable Q p (m.base_ref i r B c d a hn j j) hp'
    exact measurable_const.mul (Complex.continuous_re.measurable.comp
      (measurable_physicalHeatKernelField ht (fun u => product (p u)) hm'))
  · intro R hR u v z hz
    have hh' (u) : ham (p u) = Q.A u := by
      unfold ham Q
      rw [hp',Sample.A,m.base_ref]
    rw [hh',hh']
    exact hf i r d hG hn hi hl hb hm rfl hp j hj hw hw₁ hw₂ hR hz

end Critical.Shield.Alarm.OffBall.Source.Mark

