import Critical.ClockMeasuredRestrict

/-! A common larger constant leaves every partition node, time
and reading unchanged. -/
noncomputable section
namespace Critical
open Filter

theorem Secant.Piece.weaken {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {v : F} {A B : ℝ} (h : Secant.Piece f v A) (he : A ≤ B) :
    Secant.Piece f v B := by
  obtain ⟨g,hg,hg'⟩ := h.diff
  exact ⟨h.cont,h.lip,g,hg,hg'.mono fun _ ht h => (ht h).trans he⟩

namespace Trajectory.Chart
open Modes TwoLoop
variable {K D N δ c : ℝ}

namespace Partition
variable (p : Partition K N δ c)

def increase (hd : K ≤ D) (hn : 0 < N) : Partition D N δ c where
  n := p.n
  θ := p.θ
  length := p.length
  count := p.count.trans (mul_le_mul_of_nonneg_right hd (by positivity))
  nonneg := p.nonneg
  anchor := p.anchor
  speed j hj := by
    obtain ⟨f,h₀,h₁,hf⟩ := p.speed j hj
    exact ⟨f,h₀,h₁,hf.weaken (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hn.le _)) hn.le) (p.nonneg j hj))⟩
  rate := p.rate

variable {p} {x y d : ℝ}

theorem Track.increase (h : p.Track x y d) (hd : K ≤ D) (hn : 0 < N) (hs : 0 ≤ d) :
    (p.increase hd hn).Track x y d := by
  obtain ⟨z,hx,hy,hz⟩ := h
  refine ⟨z,hx,hy,?_⟩
  intro j hj
  obtain ⟨f,g,hf,hg,h₁,h₂,h₃⟩ := hz j hj
  have hh : fieldCost K N c ≤ fieldCost D N c :=
    mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le
  have he : sensitivity K N δ d ≤ sensitivity D N δ d :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hn.le _)) hs
  exact ⟨f,g,hf,hg,h₁.weaken (mul_le_mul_of_nonneg_left hh (p.nonneg j hj)),h₂.trans hh,
    h₃.weaken (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

theorem Readings.increase {G H : KineticMatrix} (h : p.Readings G H x y)
    (hd : K ≤ D) (hn : 0 < N) : (p.increase hd hn).Readings G H x y := by
  obtain ⟨ht,U,V,hh⟩ := h
  refine ⟨ht.increase hd hn zero_le_one,U,V,?_⟩
  intro l m hl
  obtain ⟨h₁,h₂,h₃⟩ := hh l m hl
  have he := div_le_div_of_nonneg_right hd hn.le
  exact ⟨h₁.trans he,h₂.trans he,h₃.increase hd hn hn.le⟩

end Partition

theorem Adjacent.increase {q : Chart} {i : Cutoff} {x : ℝ} {j : ℕ}
    (h : q.Adjacent i x j K δ c) (hk : 0 ≤ K) (hd : K ≤ D)
    (hn : 1 ≤ scale j) (hδ : 0 < δ) : q.Adjacent i x j D δ c := by
  obtain ⟨e,f,b,he,hf,me,mf,ht,hg,hr⟩ := h
  exact ⟨e,f,b.increase hd (scale_pos j),he,hf,me.increase hk hd hn hδ,
    mf.increase hk hd hn hδ,ht,hg.mono hd,hr.increase hd (scale_pos j)⟩

end Trajectory.Chart
end Critical
