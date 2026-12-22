import Critical.JointOffVelocity

/-! A single cell concentration constant applies to every retained
stage, including the shortened last arc. The tested kernel is that
of the actual nonlinear velocity. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {a A z₁ S T : ℝ}

theorem interval (r : v.Retained) {j : ℕ} (hj : j ≤ r.k)
    {x : ℝ} (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    v.p.r.t j ≤ (Real.exp x)^2 ∧ (Real.exp x)^2 ≤ v.p.r.t (j+1) := by
  constructor
  · have hb := Real.exp_le_exp.mpr hx.1
    rw [Visit.Retained.logRadius,if_pos hj,Real.exp_log (Real.sqrt_pos.mpr (v.p.r.pos _))] at hb
    exact (Real.sqrt_le_iff.mp hb).2
  · have hb := Real.exp_le_exp.mpr hx.2
    have hu : 0 < (if j+1 ≤ r.k then v.p.r.t (j+1) else v.cut) := by
      split
      · exact v.p.r.pos _
      · exact v.positive
    rw [Visit.Retained.logRadius,Real.exp_log (Real.sqrt_pos.mpr hu)] at hb
    have hw := (pow_le_pow_left₀ (Real.exp_pos x).le hb 2).trans_eq (Real.sq_sqrt hu.le)
    split at hw
    · exact hw
    · have he : j = r.k := by omega
      subst j
      exact hw.trans r.next.le

theorem velocities (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hz₁ : 0 < z₁) (ha : 0 < a) (hA : 1 ≤ A) (hs : 0 ≤ S) (htest : 0 ≤ T) (k : ℕ) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : v.Retained) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {z₀ : ℝ}, 0 ≤ z₀ → z₀ ≤ z₁ → z₀^2 ≤ S*(1+Real.log v.p.i.length)^k/v.p.i.length →
        RoughWindow (supply P) (r.field j x) (Force.eighth x) (Real.exp x)
          v.p.i.length z₀ z₁ a A →
      ∀ {R : ℝ}, Real.exp x ≤ R → ∀ ψ : Test,
        (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
        Nonempty (Colored (supply P) v.p.i.length (Real.exp x/R) C k (slope r j x ψ)) := by
  obtain ⟨D,γ,hd,hγ,hM⟩ := Gaussian.link_bound
  obtain ⟨C,hC,hc⟩ := physical_flow W φ m h hl hb (by norm_num : (0:ℝ) < 1/8) (1/8)
    hγ hd hz₁ ha hA hs htest k
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (hc.and (fits q.setup (2*Real.pi)))
  refine ⟨C,2*N₀,hC,?_⟩
  intro s v ho hlen r j hj x hx z₀ hz hzz hprice htail R hR ψ hψ
  obtain ⟨h₁,h₂⟩ := interval m r hj hx
  have hj' := (hj.trans r.prior).trans_lt v.inside
  let e (z) := Classical.choice (r.exists_field ho.regular hj hx z)
  have he (z) : r.field j x z =
      -(v.p.pre j).V z + (v.p.pre j).V z * (e z).R * (v.p.pre j).V z := by
    have hu := r.field_eq j x z
    rw [min_eq_left hj] at hu
    exact hu (e z)
  rw [slope_eq r ho hj hx ψ]
  generalize hV : r.field j x = V at he htail ⊢
  let b := e
  generalize he' : e = e' at he
  clear b he' e
  have hn := ho.high
  generalize hp : v.p = p at *
  obtain ⟨N,i,c,ξ,G,hG,hn',u,_,start,hd',hm,_,rfl⟩ := ho
  change u.t j ≤ (Real.exp x)^2 at h₁
  change (Real.exp x)^2 ≤ u.t (j+1) at h₂
  change j < u.k at hj'
  change 2*N₀ ≤ i.length at hlen
  change i.length ≤ 2*N at hn
  obtain ⟨hcost,hfit⟩ := hN₀ N (by linarith only [hn,hlen])
  have hw : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact h₂.trans (u.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h₂)
    (by positivity : 0 ≤ 2*Real.pi)).trans ((hfit i start.low).patch u _ hj')
  have ht : 1/8*(Real.exp x)^2 = radiusTime x/8 := by unfold radiusTime; ring
  have ht' : 4*(radiusTime x/8) ≤ 1 := by
    unfold radiusTime
    linarith only [pow_le_one₀ (Real.exp_pos x).le hw (n := 2)]
  rw [show V = _ from funext he] at htail ⊢
  exact hcost i u hG hn' start.low hm hd' j hj' (Real.exp_pos x) h₁ h₂ hR (Force.eighth x)
    ht.le ht.ge ht' e' hz hzz hprice htail (hM hG x hw hπ) ψ hψ

end Critical.Shield.Alarm.OffBall.Source
