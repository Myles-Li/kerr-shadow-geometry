import Kerr.Inball
import Kerr.Sharp
import Kerr.Circum

namespace Kerr
noncomputable section

/-- The horizontal width is minimal among widths in all directions.
The projected width in a unit direction is at least the distance between
the two explicitly exhibited projections. -/
theorem minimum_width {a d s L U : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (he : horizontalEnds a d s L U) (v w : ℝ) (hvw : v^2+w^2 = 1) :
    ∃ x y X Y, NonEscape a d s x y ∧ NonEscape a d s X Y ∧
      v*(x-X)+w*(y-Y) = U-L := by
  have hi := (unique_maximal_inball hd had he).1
  let m := (L+U)/2
  let r := (U-L)/2
  refine ⟨m+r*v, r*w, m-r*v, -(r*w), hi.2 _ _ ?_, hi.2 _ _ ?_, ?_⟩
  · change (m+r*v-m)^2+(r*w-0)^2 ≤ r^2
    linarith [congrArg (fun z : ℝ => r^2*z) hvw]
  · change (m-r*v-m)^2+(-(r*w)-0)^2 ≤ r^2
    linarith [congrArg (fun z : ℝ => r^2*z) hvw]
  · unfold r
    linear_combination (U-L) * hvw

theorem diameter_all {a d s t : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (ht : optimum (d^2+s^2) t) :
    (∀ u y v w, NonEscape a d s u y → NonEscape a d s v w →
      (u-v)^2+(y-w)^2 ≤ 4*heightSq (d^2+s^2) t) ∧
    ∃ y, NonEscape a d s ((t-1)*s) y ∧ NonEscape a d s ((t-1)*s) (-y) ∧
      (y-(-y))^2 = 4*heightSq (d^2+s^2) t := by
  constructor
  · intro u y v w h k
    linarith [circum_bound hd had ht h, circum_bound hd had ht k,
      sq_nonneg (u+v-2*((t-1)*s)), sq_nonneg (y+w)]
  · have ht0 : 0 < t := by linarith [ht.1]
    have hy := Real.sq_sqrt (show 0 ≤ heightSq (d^2+s^2) t by unfold heightSq; positivity)
    exact ⟨_, vertical_contact hd had ht hy, vertical_contact hd had ht ((neg_sq _).trans hy),
      by linarith⟩

end
end Kerr


#print axioms Kerr.minimum_width
#print axioms Kerr.diameter_all
