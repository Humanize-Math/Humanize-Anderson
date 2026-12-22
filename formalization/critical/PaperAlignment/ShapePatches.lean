import Critical.JointPointPatches
import PaperAlignment.ShapeChordStart

/-! The localization length and the covariance weight can be chosen
on the full segment. Dependence on the shape in these estimates is
through the range of the initial tape, hence through its radius. -/
noncomputable section
namespace Critical.Shield.Alarm
open scoped ENNReal
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open TwoLoop.Return.FinitePart
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance sweepPatchesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Readout Modes Seed Method

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {α C : ℝ}

variable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) (L B : ℝ)

theorem segment_patches (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℝ in atTop,
    ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {N : ℝ} {i : Cutoff} {c x : ℝ} {G : KineticMatrix}
      (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
      (r : Mesh q.setup N (micro L B i)),
      Fits q.setup N ⌊i.length⌋₊ m.width.B → Start (segment φ ψ t₀ ht₀) (Seed.copy W 0) q.setup L B N i →
      Seed.Principal (matrixKinetic G hG) → |c-1| ≤ L/i.ε^2 → n = i.length →
      ∀ {u : ℝ} (hu : 0 < u), u ∈ Icc (α/2) (2*α) →
        Course.Covered (physical W (segment φ ψ t₀ ht₀) m L B N i c x hG hn r) P hu C := by
  obtain ⟨A,S,hA,hS,h⟩ := kernel_estimates (half_pos hα) (2*α)
    (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  let C := max (S+2+m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B) (A*2^4*(2*(2*S+3))^4 + 1)
  have hc : 1 ≤ C := le_trans (le_add_of_nonneg_left (by positivity)) (le_max_right _ _)
  have hC := zero_le_one.trans hc
  refine ⟨C,hC,?_⟩
  filter_upwards [h,coarse_scales q.setup hα,eventually_ge_atTop (1:ℝ)] with n h hn' hn₀
  intro t₀ ht₀ N i c x G hG hn r fit start hp hm he u hu hu'
  subst n
  intro j hj w hw hw₁ hw₂ b U V χ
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
  have hmatch (z : Space Ω) : V z = (p (m.data W (segment φ ψ t₀ ht₀) i r j z)).effective :=
    snapshot_match i m r B c hn j W (segment φ ψ t₀ ht₀) p hp' z (b z)
  have hreach : F + w + m.padding (segment φ ψ t₀ ht₀) i r j ≤ C*i.length*w :=
    reach_bound start.hl start.hb hn₁ hn₂ hj hw hw₁ (le_max_left _ _)
  have hlow' : 0 ≤ C*i.length*w := mul_nonneg (mul_nonneg hC i.length_pos.le) hw.le
  refine ⟨C*i.length*w,hlow',le_rfl,⟨?_⟩⟩
  exact hcell.patches W (segment φ ψ t₀ ht₀) i m r hj hw hreach χ hmatch hC
    (cell_cost hn₀ hw hS hA (le_max_right _ _))
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hc)
      (Real.rpow_nonneg i.length_pos.le _))

theorem segment_mixing (hα : 0 < α) (hd : DiagonalTail (α/2) (2*α)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ n : ℝ in atTop,
    ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {N : ℝ} {i : Cutoff} {c x : ℝ} {G : KineticMatrix}
      (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
      (r : Mesh q.setup N (micro L B i)),
      Fits q.setup N ⌊i.length⌋₊ m.width.B → Start (segment φ ψ t₀ ht₀) (Seed.copy W 0) q.setup L B N i →
      Seed.Principal (matrixKinetic G hG) → |c-1| ≤ L/i.ε^2 → n = i.length →
      ∀ {u : ℝ} (hu : 0 < u), u ∈ Set.Icc (α/2) (2*α) →
        Course.Blended (physical W (segment φ ψ t₀ ht₀) m L B N i c x hG hn r) P hu C γ := by
  obtain ⟨A,b,hA,hb,hs⟩ := hd.sources (half_pos hα)
  let δ := 10*q.setup.δ
  have hd' : 0 < δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨κ,hκ,hloc⟩ := matrix_localize hd' (by unfold heatCost; positivity : 0 ≤ heatCost)
  let g := decayRate β b κ
  let D := (3+Real.exp g)*entryCost δ A κ
  let K := tapeRange m (m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B)
  have hg : 0 < g := decayRate_pos q.setup.beta hb hκ
  have hD : 0 ≤ D := by unfold D entryCost; positivity
  have hK : 0 ≤ K := by
    have := m.dependency_pos
    have := m.separation_pos (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B
    unfold K tapeRange
    positivity
  refine ⟨(Fintype.card (Fin 2 → Bool):ℝ)*cumulantWeightSum (Fin 2)*D^2,g/(K+2),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cumulantWeightSum_nonneg _)) (sq_nonneg _),
    by positivity,?_⟩
  filter_upwards [spill_cost q.setup,coarse_scales q.setup (mul_pos (by norm_num : (0:ℝ)<2) hα),
    eventually_ge_atTop (1:ℝ)] with n hc hh hn'
  intro t₀ ht₀ N i c x G hG hn r fit start hp hm he u hu hu'
  subst n
  intro j hj w hw hw₁ hw₂ ha b U V k
  change j < r.k at hj
  change r.t j ≤ w^2 at hw₁
  change w^2 ≤ r.t (j+1) at hw₂
  have hw₃ : w ≤ Real.exp (-(β/2*i.length)) := by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [sq (Real.exp _),← Real.exp_add]
    exact (hw₂.trans (r.last _ hj)).trans
      (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left start.high q.setup.beta.le]))
  obtain ⟨hw₄,hπ,hα',_⟩ := hh hw hw₃
  have hw₅ : 4*(u*w^2) ≤ 1 := by
    linarith only [hα',mul_le_mul_of_nonneg_right hu'.2 (sq_nonneg w)]
  have he := hs hw hw₄ hπ (mul_pos hu (sq_pos_of_pos hw))
    (mul_le_mul_of_nonneg_right hu'.1 (sq_nonneg w))
    (mul_le_mul_of_nonneg_right hu'.2 (sq_nonneg w)) hw₅ hG
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  obtain ⟨p,hp',_,hcost⟩ := snapshots i m r B c hn j hG fit start.good hp
    (base_clipped i B c d j start.hl start.hb hm) hj hw hw₁ hw₂
  have hn₁ : 1 ≤ (⌊i.length⌋₊:ℝ) := by
    exact_mod_cast (show 1 ≤ ⌊i.length⌋₊ by simpa using Nat.floor_mono hn')
  have hn₂ := Nat.floor_le i.length_pos.le
  let data := m.data W (segment φ ψ t₀ ht₀) i r j
  have hU (z) : (p (data z)).U = (m.live W (segment φ ψ t₀ ht₀) i r B c d a hn j).start.V z := by
    rw [hp']
    unfold data
    cases j with
    | zero => rfl
    | succ j' => exact m.same_potential W (segment φ ψ t₀ ht₀) i r B c d a hn (j'+1) z j' (Nat.le_succ j') (fun _ => true)
  have hV (z) : V z = (p (data z)).effective :=
    snapshot_match i m r B c hn j W (segment φ ψ t₀ ht₀) p hp' z (b z)
  have ha' (l : ℕ) (hl : l < j) (b) := (measureReal_mono
    (m.alarms W r a hn (original W (segment φ ψ t₀ ht₀) i B c d) l b)).trans (ha l hl b)
  have hmix := physical_proxies W (segment φ ψ t₀ ht₀) i m r B c d a hn j k hn₁ hn₂ hj hw hw₄ hw₁ hκ
    (m.separation_pos (segment φ ψ t₀ ht₀) L B).le (padded m (segment φ ψ t₀ ht₀) start.hl start.hb hj hw hw₁)
    (hc r start.low hn hn₂) ha' (fun z => p (data z)) hU hV
    (fun z => hloc hw hw₄ hπ hG _ (hcost _)) he
  exact hmix.mixing k hw hD hK hg

end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance sweepCutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

open Alarm.Mass.Force

theorem segment_cut_bounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ᶠ N in atTop,
    ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1),
    ∀ {a : Course (Space Ω) m}, a.i.length = N → AdmissibleRecord W (segment φ ψ t₀ ht₀) q m L B J a →
    ∀ {j}, j < a.r.k → priorSafe a P j → ∀ {x}, x ∈ a.r.arc j →
      CutBounds a P j x C H (peeling x) := by
  let α : ℝ := 1/16
  have hα : 0 < α := by norm_num [α]
  obtain ⟨A,b,hA,hb,hb'⟩ := segment_mixing W φ ψ m (L+1) B hα
    (diagonal_tail (half_pos hα) _)
  obtain ⟨H,hH,hh⟩ := integrated_mixing hb hA
  obtain ⟨C,hC,hc⟩ := segment_patches W φ ψ m (L+1) B hα
  refine ⟨C,H,hC,hH,?_⟩
  filter_upwards [hb',hc] with N hbc hcp
  intro t₀ ht₀ a ha he j hj hs x hx
  have hpre : a.Blended P hα A b ∧ a.Covered P hα C := by
    have hu := he.origin
    clear he hs hx hj
    obtain ⟨R,i,c,ξ,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := hu
    exact ⟨hbc (x := ξ) ht₀ hG hn r fit start hp hm ha.symm hα ⟨by linarith, by linarith⟩,
      hcp (x := ξ) ht₀ hG hn r fit start hp hm ha.symm hα ⟨by linarith, by linarith⟩⟩
  obtain ⟨hl,hu⟩ := arc_interval (a := a) hj hx
  obtain ⟨b,hb⟩ := he.frozen hj hx
  have hp := hs.exponential he hj.le
  have hw := Real.exp_pos x
  have ht := mul_pos hα (sq_pos_of_pos hw)
  have hc' : CutBounds a P j x C H ht := by
    unfold CutBounds
    rw [hb]
    refine ⟨fun k => hh k hw (hpre.1 j hj hw hl hu hp b k),?_⟩
    exact hpre.2 j hj hw hl hu b
  have hu {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s = t) :
      CutBounds a P j x C H hs → CutBounds a P j x C H ht := by subst t; exact id
  exact hu ht (peeling x) (by unfold radiusTime α; ring) hc'

end Critical.Shield.Method
end
