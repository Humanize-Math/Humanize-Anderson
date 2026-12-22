import Critical.ClockModeKernel

/-! The proper-time cubic source separates into a leading part, a scalar part
and a part linear in the kinetic matrix. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes
set_option maxHeartbeats 550000

variable {G D : KineticMatrix} {k : Grid 4} {t a b c e : ℝ}

def treesRaw (G : KineticMatrix) (k : Grid 4) (x : ℝ) :=
  10*entryRaw G k 0 0 0 0 x + 20*entryRaw G k 0 0 0 1 x + 20*entryRaw G k 0 0 1 0 x +
  12*entryRaw G k 0 0 1 1 x + 20*entryRaw G k 0 1 1 0 x + 12*entryRaw G k 1 0 1 0 x +
  12*entryRaw G k 0 1 0 1 x + 22*entryRaw G k 1 1 1 1 x + 44*entryRaw G k 0 1 1 1 x +
  44*entryRaw G k 1 0 1 1 x

def baseRaw (G : KineticMatrix) (k : Grid 4) (x : ℝ) :=
  4*eRaw G k 2 x+2*1

def pairRaw (G : KineticMatrix) (k : Grid 4) (n a x : ℝ) :=
  2*(eRaw G k a x-kRaw G k a x)+n*jRaw G k a x

def mainRaw (G : KineticMatrix) (k : Grid 4) (x : ℝ) :=
  κ*(2*pairRaw G k 3 1 x + 6*pairRaw G k 3 2 x + 2*pairRaw G k 2 2 x -
    (12*(4*kRaw G k 1 x+2*eRaw G k 1 x)+2*(4*kRaw G k 2 x+2*eRaw G k 2 x)) + treesRaw G k x)

def kineticRaw (G : KineticMatrix) (k : Grid 4) (x : ℝ) :=
  -2*(2*(x*kRaw G k 1 x)+8*(x*kRaw G k 2 x)+
    (4*(x*kRaw G k 2 x)+2*(x*eRaw G k 2 x)))

def raw (G D : KineticMatrix) (b : ℝ) (k : Grid 4) (x : ℝ) :=
  baseRaw G k x + b*mainRaw G k x + axisValue D k*kineticRaw G k x

theorem trees_blend (G : KineticMatrix) (t : ℝ) (k : Grid 4) :
    Blend G t k (treesRaw G k) (trees G t k) := by
  have h := (entry_blend G t 0 0 0 0 k).scale 10
  have h := h.add ((entry_blend G t 0 0 0 1 k).scale 20)
  have h := h.add ((entry_blend G t 0 0 1 0 k).scale 20)
  have h := h.add ((entry_blend G t 0 0 1 1 k).scale 12)
  have h := h.add ((entry_blend G t 0 1 1 0 k).scale 20)
  have h := h.add ((entry_blend G t 1 0 1 0 k).scale 12)
  have h := h.add ((entry_blend G t 0 1 0 1 k).scale 12)
  have h := h.add ((entry_blend G t 1 1 1 1 k).scale 22)
  have h := h.add ((entry_blend G t 0 1 1 1 k).scale 44)
  exact h.add ((entry_blend G t 1 0 1 1 k).scale 44)

theorem base_blend (G : KineticMatrix) (t : ℝ) (k : Grid 4) :
    Blend G t k (baseRaw G k) (leading G t k) := by
  have he : leg G t k = E G t 2 k := by
    unfold E leg
    norm_num
  rw [leading,he]
  exact ((E_blend G t 2 k).scale 4).add ((Blend.constant G t k).scale 2)

theorem pair_blend (G : KineticMatrix) (t n a : ℝ) (k : Grid 4) :
    Blend G t k (pairRaw G k n a)
      (2*(E G t a k-K G t a k)+n*J G t a k) :=
  (((E_blend G t a k).sub (K_blend G t a k)).scale 2).add ((J_blend G t a k).scale n)

theorem cubic_blend (G D : KineticMatrix) (t b : ℝ) (k : Grid 4) :
    Blend G t k (raw G D b k) (cubic G D t b k) := by
  have hp (n a : ℝ) : Blend G t k
      (fun x => b*κ*pairRaw G k n a x-2*(axisValue D k*(x*kRaw G k a x)))
      (pair G D t b n a k) :=
    ((pair_blend G t n a k).scale (b*κ)).sub ((XK_blend G D t a k).scale 2)
  have h₀ := (((hp 3 1).scale 2).add ((hp 3 2).scale 6)).add ((hp 2 2).scale 2)
  have h₁ := (((K_blend G t 1 k).scale 4).add ((E_blend G t 1 k).scale 2)).scale 12
  have h₂ := (((K_blend G t 2 k).scale 4).add ((E_blend G t 2 k).scale 2)).scale 2
  have h₃ := (((XK_blend G D t 2 k).scale 4).add ((X_blend G D t 2 k).scale 2)).scale 2
  have hm := ((((h₁.add h₂).scale (b*κ)).add h₃).scale (-1))
  have he := (((base_blend G t k).add h₀).add hm).add ((trees_blend G t k).scale (b*κ))
  convert he using 1
  funext x
  unfold raw mainRaw kineticRaw xRaw arg axisValue
  ring

theorem raw_cont (G : KineticMatrix) (k : Grid 4) :
    Continuous (baseRaw G k) ∧ Continuous (mainRaw G k) ∧ Continuous (kineticRaw G k) := by
  have hp (n a : ℝ) := (pair_blend G 1 n a k).cont
  have he (a : ℝ) := (E_blend G 1 a k).cont
  have hk (a : ℝ) := (K_blend G 1 a k).cont
  have ht := (trees_blend G 1 k).cont
  refine ⟨(base_blend G 1 k).cont,?_,?_⟩
  · unfold mainRaw; fun_prop
  · unfold kineticRaw; fun_prop

theorem scaled_raw (G D : KineticMatrix) (t b : ℝ) (k : Grid 4) :
    scaled (raw G D b k) t = scaled (baseRaw G k) t +
      b*scaled (mainRaw G k) t + axisValue D k*scaled (kineticRaw G k) t := by
  obtain ⟨hx,hy,hz⟩ := raw_cont G k
  have hc : Continuous (fun v => v*t) := by fun_prop
  have h₀ : Continuous (fun v => baseRaw G k (v*t)) := hx.comp hc
  have h₁ : Continuous (fun v => b*mainRaw G k (v*t)) := continuous_const.mul (hy.comp hc)
  have h₂ : Continuous (fun v => axisValue D k*kineticRaw G k (v*t)) :=
    continuous_const.mul (hz.comp hc)
  unfold scaled raw
  rw [intervalIntegral.integral_add ((h₀.add h₁).intervalIntegrable _ _)
      (h₂.intervalIntegrable _ _),intervalIntegral.integral_add
      (h₀.intervalIntegrable _ _) (h₁.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

end Critical.TwoLoop.Quadrature

