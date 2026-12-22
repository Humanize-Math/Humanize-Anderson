import Critical.AlarmGeometry
import Critical.AlarmTapeCost
import Critical.AlarmRadii

/-! Patches of the actual retained field, uniformly over all cuts of the
painted evolution, all mesh sizes and all heat times in a fixed ratio
interval. The constants are selected before the matrix and sample. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Readout Modes Seed Method

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {α C : ℝ}

def Course.Covered {s : Setup β} {m : Method s} (p : Course (Space Ω) m)
    (P : ProbabilityMeasure Ω) (hα : 0 < α) (C : ℝ) : Prop :=
  ∀ (k : ℕ), k < p.r.k → ∀ {w : ℝ} (hw : 0 < w), p.r.t k ≤ w^2 → w^2 ≤ p.r.t (k+1) →
    ∀ (b : ∀ z, Stage p.a ((p.pre k).A z) (w^2) (10*s.δ)),
    let U (z : Space Ω) := (p.pre k).V z
    let V (z : Space Ω) := -U z + U z * (b z).R * U z
    ∀ ψ, ∃ D : ℝ, 0 ≤ D ∧ D ≤ C*p.i.length*w ∧
      Nonempty (Patches (law P : Measure (Space Ω)) V (mul_pos hα (sq_pos_of_pos hw)) ψ
        w D (C*w^2*p.i.length^4) (C*w^2*p.i.length^(-60:ℝ)))

theorem Visit.Retained.patches {s : Setup β} {m : Method s} {scope : Course (Space Ω) m → Prop}
    {v : Visit (law P : Measure (Space Ω)) scope} (b : v.Retained)
    {hα : 0 < α} (h : v.p.Covered P hα C) :
    let w := v.p.i.length^(-20:ℝ)*v.radius
    ∀ ψ, ∃ D : ℝ, 0 ≤ D ∧ D ≤ C*v.p.i.length*w ∧
      Nonempty (Patches (law P : Measure (Space Ω)) b.effective (mul_pos hα v.positive) ψ
        w D (C*w^2*v.p.i.length^4) (C*w^2*v.p.i.length^(-60:ℝ))) :=
  h b.k (b.prior.trans_lt v.inside)
    (mul_pos (Real.rpow_pos_of_pos v.p.i.length_pos _) v.radius_pos) b.start b.next.le b.stage

variable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) (L B : ℝ)

theorem physical_patches_interval (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℝ in atTop,
    ∀ {N : ℝ} {i : Cutoff} {c x : ℝ} {G : KineticMatrix}
      (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
      (r : Mesh q.setup N (micro L B i)),
      Fits q.setup N ⌊i.length⌋₊ m.width.B → Start φ (Seed.copy W 0) q.setup L B N i →
      Seed.Principal (matrixKinetic G hG) → |c-1| ≤ L/i.ε^2 → n = i.length →
      ∀ {u : ℝ} (hu : 0 < u), u ∈ Icc (α/2) (2*α) →
        Course.Covered (physical W φ m L B N i c x hG hn r) P hu C := by
  obtain ⟨A,S,hA,hS,h⟩ := kernel_estimates (half_pos hα) (2*α)
    (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  let C := max (S+2+m.separation φ L B) (A*2^4*(2*(2*S+3))^4 + 1)
  have hc : 1 ≤ C := le_trans (le_add_of_nonneg_left (by positivity)) (le_max_right _ _)
  have hC := zero_le_one.trans hc
  refine ⟨C,hC,?_⟩
  filter_upwards [h,coarse_scales q.setup hα,eventually_ge_atTop (1:ℝ)] with n h hn' hn₀
  intro N i c x G hG hn r fit start hp hm he u hu hu'
  subst n
  intro j hj w hw hw₁ hw₂ b U V ψ
  change j < r.k at hj
  change r.t j ≤ w^2 at hw₁
  change w^2 ≤ r.t (j+1) at hw₂
  have hw₃ : w ≤ Real.exp (-(β/2*i.length)) := by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [sq (Real.exp _),← Real.exp_add]
    exact (hw₂.trans (r.last _ hj)).trans
      (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left start.high q.setup.beta.le]))
  obtain ⟨hw₄,hπ,hα',hpot⟩ := hn' hw hw₃
  obtain ⟨hw₅,hpot'⟩ := fine_scales start.hl start.hb start.low start.high start.bottom hpot hw
    ((r.first _ hj.le).trans hw₁)
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  obtain ⟨p,hp',hsize,hcost⟩ := snapshots i m r B c hn j hG fit start.good hp
    (base_clipped i B c d j start.hl start.hb hm) hj hw hw₁ hw₂
  have hs : ∀ t, Travels (p t).U w := by
    intro t y R f hf
    rw [hp' t]
    exact propagate i m r B c d a hn j hw.le hj (Real.sqrt_le_iff.mpr ⟨hw.le,hw₁⟩) t hf
  have hm' : ∀ f, Measurable (fun t => (p t).effective f) :=
    snapshot_measurable (m.startAt i r B c d a hn j j) p (m.base_ref i r B c d a hn j j) hp'
  have hlow : α/2*w^2 ≤ u*w^2 := mul_le_mul_of_nonneg_right hu'.1 (sq_nonneg _)
  have hhigh : u*w^2 ≤ 2*α*w^2 := mul_le_mul_of_nonneg_right hu'.2 (sq_nonneg _)
  have hsmall : 2*(u*w^2) ≤ 1 := by linarith only [hhigh,hα']
  have hn₁ : 1 ≤ (⌊i.length⌋₊:ℝ) := by
    have hp' : (0:ℕ) < ⌊i.length⌋₊ := by exact_mod_cast hn
    exact_mod_cast (show (1:ℕ) ≤ ⌊i.length⌋₊ from hp')
  have hn₂ := Nat.floor_le i.length_pos.le
  let F := footprint m r ⌊i.length⌋₊ S w j
  have hcell := h hw hw₅ hw₄ hπ (mul_pos hu (sq_pos_of_pos hw)) hlow hhigh hsmall
    hG p hcost hs (fun t => (hsize t).trans hpot') hm' F (by
      intro z t t' htt y hy f hf
      rw [hp' t,hp' t']
      exact agreement i m r B c d a hn j hn₁ j
        (fun l z' hz => htt l z' (within_footprint hn₁ hj hw hy hz)) f hf)
  have hmatch (z : Space Ω) : V z = (p (m.data W φ i r j z)).effective :=
    snapshot_match i m r B c hn j W φ p hp' z (b z)
  have hreach : F + w + m.padding φ i r j ≤ C*i.length*w :=
    reach_bound start.hl start.hb hn₁ hn₂ hj hw hw₁ (le_max_left _ _)
  have hlow' : 0 ≤ C*i.length*w := mul_nonneg (mul_nonneg hC i.length_pos.le) hw.le
  refine ⟨C*i.length*w,hlow',le_rfl,⟨?_⟩⟩
  exact hcell.patches W φ i m r hj hw hreach ψ hmatch hC
    (cell_cost hn₀ hw hS hA (le_max_right _ _))
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hc)
      (Real.rpow_nonneg i.length_pos.le _))

theorem physical_patches (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℝ in atTop,
    ∀ {N : ℝ} {i : Cutoff} {c x : ℝ} {G : KineticMatrix}
      (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
      (r : Mesh q.setup N (micro L B i)),
      Fits q.setup N ⌊i.length⌋₊ m.width.B → Start φ (Seed.copy W 0) q.setup L B N i →
      Seed.Principal (matrixKinetic G hG) → |c-1| ≤ L/i.ε^2 → n = i.length →
      Course.Covered (physical W φ m L B N i c x hG hn r) P hα C := by
  obtain ⟨C,hC,he⟩ := physical_patches_interval W φ m L B hα
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with n hn
  intro N i c x G hG hi r fit start hp hm hi'
  exact hn (x := x) hG hi r fit start hp hm hi' hα ⟨by linarith,by linarith⟩

end Critical.Shield.Alarm
