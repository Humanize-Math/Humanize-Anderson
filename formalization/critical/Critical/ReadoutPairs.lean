import Critical.ReadoutStep
import Critical.ClockSingle
import Critical.LinearLifts

/-!
# Two independent terminal cutoffs

Use one single-path estimate for each bounded family of displacements.
A separate estimate on pairs only needs a rectangle in the fast
variables, physical mass derivatives, held paths and a real-axis mesh.
The two budgets are reconciled after the terminal parameters are fixed.
-/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Lifts
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

private theorem scale_cost {A C δ η : ℝ} (hA : 0 ≤ A) (hC : A ≤ C)
    (hη : η ≤ δ) (j : ℕ) :
    A * scale j ^ (-δ) ≤ C * scale j ^ (-η) := by
  have hn : 1 ≤ scale j := by
    simpa [scale] using (scale_mono (Nat.zero_le j))
  exact mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hη))
    (Real.rpow_nonneg (scale_pos j).le _) (hA.trans hC)

theorem Propagation.increase {q : Chart} {i : Cutoff} {x A C δ η : ℝ} {j : ℕ}
    (h : q.Propagation A δ i x j) (hA : 0 ≤ A) (hC : A ≤ C) (hη : η ≤ δ) :
    q.Propagation C η i x j := by
  constructor
  · intro l hl hk
    obtain ⟨p,r,hp,hr,ht,h₁,h₂,h₃,h₄⟩ := h.1 l hl hk
    have hc := div_le_div_of_nonneg_right (scale_cost hA hC hη l) (by norm_num : (0:ℝ) ≤ 4)
    exact ⟨p,r,hp,hr,ht,h₁.trans hc,h₂.trans hc,h₃.trans hc,h₄.trans hc⟩
  · intro l hl hk
    obtain ⟨U,V,hh⟩ := h.2 l hl hk
    have hn : 0 ≤ lengthAt i (l+1) := by
      unfold lengthAt
      split
      · exact (scale_pos _).le
      · exact i.length_pos.le
    have hc := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hC hn)
      (by norm_num : (0:ℝ) ≤ 3)
    refine ⟨U,V,fun i j hij => ?_⟩
    obtain ⟨h₁,h₂,h₃⟩ := hh i j hij
    exact ⟨h₁.trans hc,h₂.trans hc,h₃.trans hc⟩

private theorem more_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {A B : ℝ} (h : Secant.Piece f v A) (hb : A ≤ B) :
    Secant.Piece f v B := by
  obtain ⟨D,hd,hm⟩ := h.diff
  refine ⟨h.cont,h.lip,D,hd,?_⟩
  filter_upwards [hm] with t ht
  exact fun hi => (ht hi).trans hb

private theorem more_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y v : E} {A B J K : ℝ} (h : Secant.Chain x y v A J) (hb : A ≤ B) (hk : J ≤ K) :
    Secant.Chain x y v B K := by
  obtain ⟨k,z,f,θ,e,hx,hy,ht,he,hp⟩ := h
  refine ⟨k,z,f,θ,e,hx,hy,ht,he.trans hk,?_⟩
  intro i hi
  obtain ⟨hθ,hf,hj⟩ := hp i hi
  exact ⟨hθ,more_piece hf (mul_le_mul_of_nonneg_left hb hθ),hj⟩

private theorem more_rectangle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N A B J K y z : ℝ} {G H : E} (h : Secant.Rectangle N A J y z G H)
    (hn : 0 ≤ N) (hb : A ≤ B) (hk : J ≤ K) : Secant.Rectangle N B K y z G H := by
  obtain ⟨a,b,c,d,D,U,hj,h₁,h₂,hl,hr⟩ := h
  refine ⟨a,b,c,d,D,U,hj.trans hk,more_chain h₁ ?_ hk,more_chain h₂ ?_ hk,hl,hr⟩
  all_goals exact mul_le_mul_of_nonneg_right hb (by unfold Secant.weight; positivity)

private theorem more_reading {α β e H V : ℝ} (h : Reading α e H V) (hb : α ≤ β) :
    Reading β e H V := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,more_piece hf (mul_le_mul_of_nonneg_right hb (abs_nonneg H)),he⟩

/-- An alignment mass at a fixed cutoff is shared by the two radii.
The mean is evaluated with the second point's matrix and coupling. -/
structure PairDirections where
  β : ℝ
  positive : 0 < β
  mean : ℕ → Cutoff → Modes.KineticMatrix → ℝ → ℝ
  align : ℕ → Record.Box → Record.Box → ℝ

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)

/-- The cutoff index k and the measurement index j may be different. -/
def Cross (b : PairDirections) (p z : ℕ → Record.Box) (k j : ℕ) (α e : ℝ) : Prop :=
  let r := q.point k (z k)
  MarkedSegment (b.mean j r.i r.G) (b.β * scale j) (scale k) α e
    (b.align k (p k) (z k)) r.c ((p j).reading (q.M j)) ((z j).reading (q.M j))

def CommonMass (b : PairDirections) (p z : ℕ → Record.Box) (j : ℕ) (α e : ℝ) : Prop :=
  |b.align (j+1) (p (j+1)) (z (j+1))| ≤ q.L * Real.exp (2*scale (j+1)) ∧
  q.Cross b p z (j+1) j α e ∧ q.Cross b p z (j+1) (j+1) α e

def AlignedMesh (b : PairDirections) (p z : ℕ → Record.Box) (j : ℕ) (α e : ℝ) : Prop :=
  let r := q.point j (z j)
  let m := b.align j (p j) (z j)
  ∃ hm : |m| ≤ q.L * Real.exp (2*scale j),
    let s : Record.Point (scale j) q.L := { r with c := m, mass := hm }
    RealAxis.PhysicalMesh φ W ((q.point j (p j)).law φ W) (s.law φ W) (e/2) ∧
    q.Cross b p z j j α (e/2)

section
variable {q φ W} {b : PairDirections} {p z : ℕ → Record.Box} {j : ℕ} {α γ e : ℝ}

theorem CommonMass.interface (h : q.CommonMass b p z j α e)
    (hg : α ≤ γ) (he : 0 ≤ e) :
    Interface γ e ((z j).reading (q.M j) - (p j).reading (q.M j))
      ((z (j+1)).reading (q.M (j+1)) - (p (j+1)).reading (q.M (j+1))) := by
  obtain ⟨_,hl,hu⟩ := h
  unfold Cross at hl hu
  have hn := scale_pos (j+1)
  have h₁ := hl.reading (mul_pos b.positive (scale_pos j)) hn
  have h₂ := hu.reading (mul_pos b.positive hn) hn
  exact ⟨_,_,by simpa only [sub_self,abs_zero] using he,more_reading h₁ hg,more_reading h₂ hg⟩

theorem AlignedMesh.align (h : q.AlignedMesh φ W b p z j α e) (hg : α ≤ γ) :
    q.Align φ W j (p j) (z j) γ e ((z j).reading (q.M j) - (p j).reading (q.M j)) := by
  obtain ⟨hm,hmesh,hd⟩ := h
  unfold Cross at hd
  have hn := scale_pos j
  exact ⟨_,hm,hmesh,more_reading (hd.reading (mul_pos b.positive hn) hn) hg⟩
end


theorem SinglePath.uniform {q : Chart} {u : ℝ} (h : q.SinglePath u)
    {R : ℝ} (hR : 0 < R) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ a : ℝ, |a| ≤ R →
      ∀ C η : ℝ, D ≤ C → η ≤ δ →
        q.Propagation C η i ((q.plan i).base + i.width*a) j := by
  obtain ⟨D,δ,hD,hδ,hr⟩ := h.propagate hR
  refine ⟨D,δ,hD,hδ,?_⟩
  filter_upwards [hr] with j hj
  filter_upwards [hj] with i hi
  intro a ha C η hC hη
  exact (hi a ha).increase hD.le hC hη

/-- Only genuinely pairwise measurements appear here. -/
def PairStep (b : PairDirections) (p z : ℕ → Record.Box) (j : ℕ) (A δ ρ κ c : ℝ) : Prop :=
  let Y := Record.Box.records.coordinates.Y p z
  let G := fun k => Record.Box.coordinates (z k) - Record.Box.coordinates (p k)
  let α := A/4 * scale j ^ (-ρ)
  let e := Real.exp (-2*c*scale j)
  LinearFlow.Comparison (Y j) (Y (j+1)) (G j) (G (j+1)) A (scale j) δ κ ∧
  (Secant.weight (scale j) (Y (j+1)) (G (j+1)) ≤ Real.exp (-κ*scale j/2) →
    q.CommonMass b p z j α e) ∧
  (Secant.weight (scale j) (Y j) (G j) ≤ Real.exp (-κ*scale j/2) →
    q.AlignedMesh φ W b p z j α e)

/-- Independent physical cutoffs, with no restriction on the ratio
of their lengths or the rates of their terminal errors. -/
structure TwoPaths : Prop where
  single : q.SinglePath u
  pair : ∃ b : PairDirections, ∀ R : ℝ, 0 < R →
    ∃ A δ ρ κ c : ℝ, 1 ≤ A ∧ 0 < δ ∧ 0 < ρ ∧ 0 < κ ∧ 0 < c ∧
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ R → |a'| ≤ R →
        let p := q.record t.1 ((q.plan t.1).base + t.1.width*a)
        let z := q.record t.2 ((q.plan t.2).base + t.2.width*a')
        q.PairStep φ W b p z j A δ ρ κ c

variable {q φ W u}

/-- The single-path constants and the constants in the two-path
measurement can be chosen independently. The final enlarged constant
also pays for the translation of the constant Gaussian. -/
theorem TwoPaths.pairs (h : q.TwoPaths φ W u) : q.Pairs φ W u := by
  intro i i' a a' m m' hi hi' ha ha'
  let R := |m| + |m'| + 1
  have hR : 0 < R := by unfold R; positivity
  have hm : |m| < R := by unfold R; linarith only [abs_nonneg m']
  have hm' : |m'| < R := by unfold R; linarith only [abs_nonneg m]
  obtain ⟨D,τ,hD,hτ,hs⟩ := h.single.uniform hR
  obtain ⟨b,hb⟩ := h.pair
  obtain ⟨A,δ,ρ,κ,c,hA,hδ,hρ,hκ,hc,hp⟩ := hb R hR
  let B := max (2*LinearFlow.factor A) 16
  let C := max D (max B (max A (12*GaussianShift.peak)))
  let η := min τ (min δ (1/2))
  have hDC : D ≤ C := le_max_left _ _
  have hB : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hAC : A ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hE : 16 ≤ C := (le_max_right _ _).trans hB
  have hF : 2*LinearFlow.factor A ≤ C := (le_max_left _ _).trans hB
  have he : η ≤ τ := min_le_left _ _
  have hd : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨C,η,ρ,κ,c,hD.trans_le hDC,
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    lt_min hτ (lt_min hδ (by norm_num)),(min_le_right _ _).trans (min_le_right _ _),
    hρ,hκ,hc,?_⟩
  filter_upwards [hp,hs,LinearFlow.Comparison.rectangle hA hδ hκ] with j hj hj' hrect
  filter_upwards [(hi.prodMk hi').eventually hj,hi.eventually hj',hi'.eventually hj',
    ha.abs.eventually (gt_mem_nhds hm),ha'.abs.eventually (gt_mem_nhds hm')] with n hn h₁ h₂ hn₁ hn₂
  obtain ⟨hr,hl,ht⟩ := hn (a n) (a' n) hn₁.le hn₂.le
  have hα : A/4 * scale j ^ (-ρ) ≤ C/4 * scale j ^ (-ρ) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hAC (by norm_num))
      (Real.rpow_nonneg (scale_pos j).le _)
  refine ⟨h₁ (a n) hn₁.le C η hDC he,h₂ (a' n) hn₂.le C η hDC he,
    more_rectangle (hrect _ _ _ _ hr) (scale_pos j).le ?_ ?_,
    fun h => (hl h).interface hα (Real.exp_pos _).le,fun h => (ht h).align hα⟩
  · have hf : 0 ≤ 2*LinearFlow.factor A := by
      have ha := zero_lt_one.trans_le hA
      unfold LinearFlow.factor LinearFlow.loss
      positivity
    linarith only [scale_cost hf hF hd j]
  · rw [neg_mul (4:ℝ) κ]
    linarith only [mul_le_mul_of_nonneg_right hE (Real.exp_pos (-(4*κ)*scale j)).le]


end Critical.Trajectory.Chart
