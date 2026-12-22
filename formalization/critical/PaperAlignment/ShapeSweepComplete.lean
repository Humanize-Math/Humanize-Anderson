import PaperAlignment.ShapeSweep

/-! Continuation on one piece and removal of the regularization at its two ends. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep.Piece
variable {X : Type*} [MetricSpace X] {p : Piece X} {x : X} {b : ℝ}

theorem complete (hx : x ∈ p.K) (hb : p.time x < b) (hb' : b ≤ p.time x+1)
    (hc : IsCompact (p.region x b)) (h : p.localResponse x b) :
    ∃ y ∈ p.K, p.time y = b ∧ p.travel x y (b-p.time x) ∧
      Paper.BL.ld (p.law x) (p.law y) ≤ 3*p.e := by
  obtain ⟨r,hr,hstep⟩ :=
    uniform_step hc (fun z s => p.time z+s ≤ b → p.response z s) h
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-p.time x)/r)
  have hn' : 0 < (n:ℝ) := (div_pos (sub_pos.mpr hb) hr).trans hn
  let d := (b-p.time x)/(n:ℝ)
  have hd : 0 < d := div_pos (sub_pos.mpr hb) hn'
  have hdr : d ≤ r := by
    rw [div_lt_iff₀ hr,mul_comm] at hn
    exact (div_le_iff₀ hn').mpr hn.le
  have he : n*d = b-p.time x := mul_div_cancel₀ _ hn'.ne'
  have hl (k : ℕ) (hk : k ≤ n) : p.time x+k*d ≤ b := by
    have := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ n by exact_mod_cast hk) hd.le
    linarith only [he,this]
  have work (k : ℕ) (hk : k ≤ n) :
      ∃ z ∈ p.K, p.time z = p.time x+k*d ∧ p.travel x z (k*d) ∧ p.test x z (k*d) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact ⟨x,hx,rfl,p.refl x,fun f _ => by simp⟩
    | succ k ih =>
      have hk' : k ≤ n := by omega
      obtain ⟨z,hz,ht,htv,hts⟩ := ih hk'
      have hreg : z ∈ p.region x b := by
        have hle := hl k hk'
        refine ⟨hz,?_,ht.trans_le hle,?_,p.law_bound hx hz (by linarith only [hle,hb']) hts⟩
        · rw [ht]
          exact le_add_of_nonneg_right (by positivity)
        · rw [ht,add_sub_cancel_left]
          exact htv
      have hnext : p.time z + d ≤ b := by
        have hle := hl _ hk
        push_cast at hle
        linarith only [ht,hle]
      obtain ⟨y,hy,hy',hyv,hys⟩ := hstep z hreg d hd hdr hnext
      rw [Nat.cast_succ,add_mul,one_mul]
      exact ⟨y,hy,by rw [hy',ht,add_assoc],p.trans htv hyv,p.test_add hts hys⟩
  obtain ⟨y,hy,ht,hv,hs⟩ := work n le_rfl
  rw [he] at ht hv hs
  exact ⟨y,hy,by linarith only [ht],hv,p.law_bound hx hy (by linarith only [hb']) hs⟩

end Sweep.Piece
end Critical.Shape
