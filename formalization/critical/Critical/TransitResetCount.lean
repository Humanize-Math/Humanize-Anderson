import Critical.TransitResetMotion

noncomputable section
namespace Critical.RealAxis
open PAM4D FixedMass MeasureTheory Filter Set Topology
open scoped NNReal FixedMass
local instance transitResetCountInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {a b N C r V : ℝ} {μ ν ρ : Law}


/-- Record the exact number of changes of initial data on a strip.
The reference may be chosen separately on either side of each change. -/
def LawSteps (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (μ ν : Law) (N C r : ℝ) (n : ℕ) : Prop :=
  ∃ p : ℕ → Law, p 0 = μ ∧ p n = ν ∧
    ∀ j < n, ∃ l : Arc φ W, (l.point 0).law = p j ∧
      (l.point 1).law = p (j+1) ∧ l.sized N C r

namespace LawSteps
variable {n k : ℕ}

theorem nil : LawSteps φ W μ μ N C r 0 :=
  ⟨fun _ => μ,rfl,rfl,fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩

theorem single (l : Arc φ W) (he : (l.point 0).law = μ) (he' : (l.point 1).law = ν)
    (hc : l.sized N C r) : LawSteps φ W μ ν N C r 1 := by
  refine ⟨fun i => if i = 0 then μ else ν,rfl,rfl,?_⟩
  intro i hi
  rw [show i = 0 by omega]
  exact ⟨l,he,he',hc⟩

theorem append (h : LawSteps φ W μ ν N C r n)
    (g : LawSteps φ W ν ρ N C r k) : LawSteps φ W μ ρ N C r (n+k) := by
  obtain ⟨p,hp,hp',ha⟩ := h
  obtain ⟨q,hq,hq',hb⟩ := g
  let f := fun j => if j ≤ n then p j else q (j-n)
  have he (j : ℕ) (hj : n ≤ j) : f j = q (j-n) := by
    rcases hj.eq_or_lt with h|h
    · subst j
      simp only [f,le_refl,if_true,hp',Nat.sub_self,hq]
    exact if_neg (not_le.mpr h)
  refine ⟨f,by simpa [f] using hp,by rw [he _ (by omega),Nat.add_sub_cancel_left,hq'],?_⟩
  intro j hj
  rcases lt_or_ge j n with hh|hh
  · rw [show f j = p j from if_pos hh.le,show f (j+1) = p (j+1) from if_pos hh]
    exact ha j hh
  rw [he j hh,he (j+1) (by omega),show j+1-n = j-n+1 by omega]
  exact hb _ (by omega)

theorem close (h : LawSteps φ W μ ν N C r n) (hn : (n:ℝ) ≤ C*N^5) :
    Resets φ W μ ν N C r := by
  obtain ⟨p,h₀,h₁,hf⟩ := h
  exact ⟨n,p,h₀,h₁,hn,hf⟩

theorem charge (h : LawSteps φ W μ ν N C r n) {C' : ℝ} (hc : C ≤ C') :
    LawSteps φ W μ ν N C' r n := by
  obtain ⟨p,h₀,h₁,hf⟩ := h
  refine ⟨p,h₀,h₁,?_⟩
  intro j hj
  obtain ⟨l,ha,hb,hs,h₀,h₁,hcost⟩ := hf _ hj
  exact ⟨l,ha,hb,hs,⟨h₀.1.trans hc,h₀.2⟩,⟨h₁.1.trans hc,h₁.2⟩,
    hcost.trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)⟩

theorem segment (h : ℝ → Anchor φ W) (hab : a ≤ b) (hN : 1 ≤ N)
    (hs : ∀ t ∈ Icc a b, (h t).sized N C r) (hv : 0 ≤ V)
    (hl : ∀ f : Fourier → ℝ, Controlled N f →
      Trajectory.Slow (fun t => (h t).average f) a b V)
    (hcost : V*(b-a) ≤ C*Real.exp (-5*r*N)) :
    LawSteps φ W (h b).law (h a).law N C r 1 := by
  let l : Arc φ W := ⟨fun t => h (retreat a b t),N,hN,V*(b-a),
    fun f hf => retreat_motion hab (hl _ hf) hv⟩
  refine single l ?_ ?_ ⟨rfl,hs _ (retreat_mem hab 0),hs _ (retreat_mem hab 1),hcost⟩
  · change (h (retreat a b 0)).law = _
    rw [retreat_zero]
  change (h (retreat a b 1)).law = _
  rw [retreat_one]

end LawSteps
end Critical.RealAxis
