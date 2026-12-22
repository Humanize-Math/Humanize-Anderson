import Critical.StripObserve
import Critical.StripSingleton

/-! Arrange for an exact initial value by translating every meter
by the same constant. This leaves rates and jumps unchanged. -/
noncomputable section
namespace Critical.Trajectory.StripChain
open Filter Set Chart Topology Body
set_option maxHeartbeats 320000

variable {a b t K N δ c d V H y₀ y₁ : ℝ} {p : StripChain Body a b}
  {F : ℕ → ℝ × Body × Body → ℝ} {U : ℕ → ℝ → Prop} {x : Body} {j : ℕ}

theorem split_distance {x y : ℝ} (hv : 0 ≤ V) (hh : 0 ≤ H) (h : |y-x| ≤ V+H) :
    ∃ z, |z-x| ≤ V ∧ |y-z| ≤ H := by
  refine ⟨max (x-V) (y-H),?_,?_⟩
  · rw [abs_le]
    constructor
    · linarith only [le_max_left (x-V) (y-H)]
    exact sub_le_iff_le_add.mpr (max_le (by linarith only [hv]) (by linarith only [abs_le.mp h]))
  rw [abs_le]
  constructor
  · have hb : max (x-V) (y-H) ≤ y+H :=
      max_le (by linarith only [abs_le.mp h]) (by linarith only [hh])
    linarith only [hb]
  linarith only [le_max_right (x-V) (y-H)]

def Steady (p : StripChain Body a b) (x : Body) (U : ℕ → ℝ → Prop)
    (F : ℕ → ℝ × Body × Body → ℝ) (V : ℝ) : Prop :=
  ∀ i < p.n, p.time i < p.time (i+1) → ∀ u ∈ p.arc i, U i u →
    NearLip (F i) (p.frame x i u) ∧ LocalRay (F i) (p.frame x i u)
      (direction ((p.field i).joint (p.frame x i u))) V

theorem Steady.translate (h : p.Steady x U F V) (z : ℝ) :
    p.Steady x U (fun j w => F j w + z) V := by
  intro i hi hl u hu ha
  obtain ⟨⟨C,hC,S,hS,hf⟩,hr⟩ := h i hi hl u hu ha
  constructor
  · refine ⟨C,hC,S,hS,fun a ha b hb => ?_⟩
    rw [dist_add_right]
    exact hf a ha b hb
  intro r h₀
  obtain ⟨T,hT,ht⟩ := hr r h₀
  refine ⟨T,hT,ht.mono ?_⟩
  intro q hq u hu
  rw [dist_add_right]
  exact hq u hu

theorem Steady.extend (h : p.Steady x U F V) (hV : 0 ≤ V) :
    ∃ G, p.Frozen x U G V ∧ ∀ j, ∀ t ∈ p.arc j, p.seen x G j t = p.seen x F j t := by
  let G (i : ℕ) := if p.time i < p.time (i+1) then F i
    else fun _ => p.seen x F i (p.time i)
  refine ⟨G,?_,?_⟩
  · intro j hj t ht hu
    unfold G
    split_ifs with hh
    · exact h _ hj hh _ ht hu
    constructor
    · refine ⟨1,zero_lt_one,univ,univ_mem,fun z _ w _ => ?_⟩
      rw [dist_self,one_mul]
      exact dist_nonneg
    intro r hr
    refine ⟨univ,univ_mem,?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    intro z _
    rw [dist_self]
    exact mul_nonneg (hV.trans hr.le) (mem_Ioi.mp hq).le
  intro j t ht
  unfold seen G
  split
  · rfl
  next h =>
    have hh := le_antisymm ht.1 (ht.2.trans (le_of_not_gt h))
    simp only [hh,seen]

end Critical.Trajectory.StripChain
