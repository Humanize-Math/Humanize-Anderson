import Critical.SeedMesh
import Critical.TraceActivation

/-!
# Activation at the radii of the physical mesh

Both mesh arguments of `elapsed` are squared radii.  The integer part
in the initial radius and its fixed normalization together cost at
most one plus half the logarithm of the normalization constant.
-/
noncomputable section
namespace Critical.Seed
open Readout

def elapsed (i : Cutoff) (τ t : ℝ) : ℝ :=
  Real.log (Real.sqrt t / Real.sqrt τ) / i.length

variable {β N L₀ B : ℝ} {i : Cutoff} {s : Setup β}

theorem location {t : ℝ} (h : 0 < t) (hl : 0 ≤ L₀) (hb : 0 < B)
    (ht : 1 + Real.log (8*(L₀+B+1))/2 ≤ β*N/20) :
    Real.log (1/Real.sqrt t) - β*N/20 ≤
      i.length*(1-elapsed i (micro L₀ B i) t) := by
  have hτ := micro_pos hl hb i
  have hd : 0 < 8*(L₀+B+1) := by positivity
  rw [one_div, Real.log_inv, elapsed, mul_sub, mul_one, mul_div_cancel₀ _ i.length_pos.ne',
    Real.log_div (Real.sqrt_pos.mpr h).ne' (Real.sqrt_pos.mpr hτ).ne',
    Real.log_sqrt hτ.le, micro, Real.log_div (Real.exp_pos _).ne' hd.ne', Real.log_exp]
  linarith only [ht, Nat.floor_le i.length_pos.le]

theorem active (r : Mesh s N (micro L₀ B i)) (j : ℕ) (hj : j < r.k)
    (hl : 0 ≤ L₀) (hb : 0 < B) (hn : N ≤ i.length) (hi : i.length ≤ 2*N)
    (ht : 1 + Real.log (8*(L₀+B+1))/2 ≤ β*N/20) {x p : ℝ}
    (hx : |x| ≤ 2*β/1000) (hp : 0 ≤ p ∧ p ≤ 1)
    (ha : p ≤ Real.exp (-(8/3)*(49/50)*i.length*
      (1+x-elapsed i (micro L₀ B i) (r.t (j+1))))) :
    ∃ q : ActiveRadius β N, q.w^2 = r.t (j+1) ∧ q.p = p := by
  have tw := r.pos (j+1)
  have hw : Real.sqrt (r.t (j+1)) ≤ Real.exp (-β*N) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩
    rw [sq, ← Real.exp_add, show -β*N + -β*N = -2*β*N by ring]
    exact r.last _ hj
  let q : ActiveRadius β N :=
    { n := i.length
      L := i.length
      x := x
      t := elapsed i (micro L₀ B i) (r.t (j+1))
      w := Real.sqrt (r.t (j+1))
      p := p
      block := ⟨hn, by linarith only [hi]⟩
      length := ⟨i.length_pos.le, by linarith⟩
      defect := hx
      radius := ⟨Real.sqrt_pos.mpr tw, hw⟩
      location := location tw hl hb ht
      probability := hp
      activation := ha }
  exact ⟨q, Real.sq_sqrt tw.le, rfl⟩

end Critical.Seed
