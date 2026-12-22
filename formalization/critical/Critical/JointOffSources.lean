import Critical.JointOffFlowMoments

/-! Conditional replacement on the physical tape for the nonlinear
increment of the retained medium. The probabilistic input is the
rough row tail on a bounded threshold interval. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {s : Seed.Setup β} (m : Method s)
  {α γ D z₁ a₀ A S T L B : ℝ}

def insertion {Z : Type} [MeasurableSpace Z] (μ : Measure Z) {t : ℝ} (ht : 0 < t)
    (V : Z → UnitTorusOperator) (M ψ : Test) : Z → ℝ :=
  observed μ id (triple M ∘ raw ht ∘ V) ψ

theorem physical_flow (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hα : 0 < α) (σ : ℝ) (hg : 0 < γ) (hd : 0 ≤ D)
    (hz₁ : 0 < z₁) (ha : 0 < a₀) (hA : 1 ≤ A) (hs : 0 ≤ S) (htest : 0 ≤ T) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N in atTop, ∀ {c : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i))
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      N ≤ i.length → |c-1| ≤ L/i.ε^2 → Seed.Principal (matrixKinetic G hG) →
      ∀ j < r.k, ∀ {w R : ℝ}, 0 < w → r.t j ≤ w^2 → w^2 ≤ r.t (j+1) → w ≤ R →
      ∀ {t : ℝ} (ht : 0 < t), α*w^2 ≤ t → t ≤ σ*w^2 → 4*t ≤ 1 →
        let a := matrixHeat G hG
        let d := matrixKinetic G hG
        let Q := (m.live W φ i r B c d a hn j).start
        ∀ b : ∀ z, Stage a (Q.A z) (w^2) (10*s.δ),
        let V (z) := -Q.V z + Q.V z * (b z).R * Q.V z
        ∀ {z₀ : ℝ}, 0 ≤ z₀ → z₀ ≤ z₁ → z₀^2 ≤ S*(1+Real.log i.length)^k/i.length →
          RoughWindow (supply P) V ht w i.length z₀ z₁ a₀ A →
          ∀ {M : Test}, Link M w D γ → ∀ ψ : Test,
          (∀ x y, ‖ψ (x,y)‖ ≤ (T/R^2)*coarsePolynomialWeight R x) →
          Nonempty (Colored (supply P) i.length (w/R) C k (insertion (supply P) ht V M ψ)) := by
  obtain ⟨H,d₀,hH,h₀,hwaves⟩ := Collar.snapshots_local m h hα σ
  obtain ⟨K,b,hK,hb',hlocal⟩ := local_flow hg h₀ hd hH
  obtain ⟨E,hE,hmom⟩ := flow_moments hg h₀ hd hH hz₁ ha hA hs
  obtain ⟨C,hC,hc⟩ := colored W φ m hl hb hb' hK htest hE k
  refine ⟨C,hC,?_⟩
  filter_upwards [hwaves,eventually_ge_atTop (1:ℝ)] with N hN hn'
  intro c i r G hG hn hi hm hp j hj w R hw hw₁ hw₂ hR t ht h₁ h₂ h₃ a d Q b V z₀ hz hzz hprice
    htail M hM ψ hψ
  obtain ⟨p,hp',hF,hdec⟩ := hN i r hG hn hi hl hb hm hp j hj hw hw₁ hw₂ ht h₁ h₂ h₃
  let Y := m.data W φ i r j
  let F (u : Tape j) := raw ht (p u).effective
  have he (z) : V z = (p (Y z)).effective := snapshot_match i m r B c hn j W φ p hp' z (b z)
  have he' (z) : F (Y z) = raw ht (V z) := congrArg (raw ht) (he z).symm
  have hy : Measurable Y := m.data_measurable W φ i r j
  have hv (f) : Measurable (fun z => V z f) := by
    simp_rw [he]
    exact (snapshot_measurable (m.startAt i r B c d a hn j j) p (m.base_ref i r B c d a hn j j)
      hp' f).comp hy
  have hsym (z f g) : ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ := by
    rw [he z]
    exact (p (Y z)).symm_eff f g
  have hlen := hn'.trans hi
  have hu : w ≤ 1 := le_of_sq_le_sq (by rw [one_pow]; exact hw₂.trans (r.unit _ hj)) zero_le_one
  have hvar : Moments (supply P) Y (triple M ∘ F) w i.length E k :=
    hmom ht hw hlen hz hzz hv hsym htail hy hF he' hdec.edges k hprice hM
  have hx : insertion (supply P) ht V M ψ = observed (supply P) Y (triple M ∘ F) ψ := by
    have eq : (triple M ∘ raw ht ∘ V) ∘ id = (triple M ∘ F) ∘ Y :=
      funext fun z => congrArg (triple M) (he' z).symm
    rw [insertion,observed,observed,eq]
  rw [hx]
  exact hc i r hj hlen hw hu hR hw₁ _ (triple_measurable hF M) (hlocal hw hM hdec) hvar ψ hψ

end Critical.Shield.Alarm.OffBall.Source
