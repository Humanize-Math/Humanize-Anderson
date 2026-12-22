import Critical.Shooting
import Critical.TransitSpan

/-! A continuous stopped reading cannot cross a band in the
increasing direction if its physical mean decreases on every retained
interval and their discrepancy is smaller than half the band width. -/
noncomputable section
namespace Critical.Shooting
open Set
set_option maxHeartbeats 260000

variable {F G : ℝ → ℝ} {a b x y R : ℝ}

private theorem no_rise (h : ContinuousOn F (Icc x y)) (hR : 0 < R)
    (he : ∀ t ∈ Icc x y, |F t| ≤ R → |F t - G t| ≤ R/24)
    (hg : ∀ u v, Icc u v ⊆ Icc x y → u ≤ v →
      (∀ t ∈ Icc u v, |F t| ≤ R) → G v ≤ G u)
    (hab : b - a = R/8) (ha : -R ≤ a) (hb : b ≤ R)
    (hx : F x ≤ a) (hy : b ≤ F y) (ho : x ≤ y) : False := by
  let f := fun t => (a+b)/2 - F t
  have hc : Crossing (R/16) f (x,y) :=
    ⟨ho,continuousOn_const.sub h,show R/16 ≤ (a+b)/2 - F x by linarith only [hx,hab],
      show (a+b)/2 - F y ≤ -(R/16) by linarith only [hy,hab]⟩
  obtain ⟨hs,hd⟩ := hc.reduce_spec (by positivity)
  let I := reduce (R/16) f (x,y)
  have ht (t : ℝ) (hh : t ∈ points I) : |F t| ≤ R := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hd.safe t hh)
    dsimp only [f] at hl hu
    exact abs_le.mpr ⟨by linarith only [ha,hu,hab],by linarith only [hb,hl,hab]⟩
  have hl : I.1 ∈ points I := left_mem_Icc.mpr hd.ordered
  have hu : I.2 ∈ points I := right_mem_Icc.mpr hd.ordered
  have h₁ := (abs_le.mp (he _ (hs hl) (ht _ hl))).1
  have h₂ := (abs_le.mp (he _ (hs hu) (ht _ hu))).2
  have h₃ := hg I.1 I.2 hs hd.ordered ht
  have h₄ : (a+b)/2 - F I.1 = R/16 := hd.left
  have h₅ : (a+b)/2 - F I.2 = -(R/16) := hd.right
  linarith only [hR,h₁,h₂,h₃,h₄,h₅]

theorem band_between_margin (h : ContinuousOn F (uIcc x y)) (hR : 0 < R)
    (he : ∀ t ∈ uIcc x y, |F t| ≤ R → |F t - G t| ≤ R/24)
    (hg : ∀ u v, Icc u v ⊆ uIcc x y → u ≤ v →
      (∀ t ∈ Icc u v, |F t| ≤ R) → G v ≤ G u)
    (hx : |F x| ≤ 7/8*R) (hy : |F y| ≤ 7/8*R) :
    ∀ t ∈ uIcc x y, |F t| ≤ R := by
  have h₀ : |F (min x y)| ≤ 7/8*R ∧ |F (max x y)| ≤ 7/8*R := by
    rcases le_total x y with hxy|hyx
    · rw [min_eq_left hxy,max_eq_right hxy]; exact ⟨hx,hy⟩
    rw [min_eq_right hyx,max_eq_left hyx]; exact ⟨hy,hx⟩
  intro t ht
  have hs : Icc t (max x y) ⊆ uIcc x y := Icc_subset_Icc ht.1 le_rfl
  have hu : Icc (min x y) t ⊆ uIcc x y := Icc_subset_Icc le_rfl ht.2
  rw [abs_le]
  constructor
  · by_contra! hh
    exact no_rise (a := -R) (b := -(7/8*R)) (h.mono hs) hR
      (fun z hz => he z (hs hz)) (fun l r hf => hg l r (hf.trans hs))
      (by ring) le_rfl (by linarith) hh.le (abs_le.mp h₀.2).1 ht.2
  by_contra! hh
  exact no_rise (a := 7/8*R) (b := R) (h.mono hu) hR
    (fun z hz => he z (hu hz)) (fun l r hf => hg l r (hf.trans hu))
    (by ring) (by linarith) le_rfl (abs_le.mp h₀.1).2 hh.le ht.1

theorem band_between (h : ContinuousOn F (uIcc x y)) (hR : 0 < R)
    (he : ∀ t ∈ uIcc x y, |F t| ≤ R → |F t - G t| ≤ R/60)
    (hg : ∀ u v, Icc u v ⊆ uIcc x y → u ≤ v →
      (∀ t ∈ Icc u v, |F t| ≤ R) → G v ≤ G u)
    (hx : |F x| ≤ 7/8*R) (hy : |F y| ≤ 7/8*R) :
    ∀ t ∈ uIcc x y, |F t| ≤ R :=
  band_between_margin h hR
    (fun t ht hu => (he t ht hu).trans (by linarith only [hR])) hg hx hy

end Critical.Shooting
