package flickrt

import (
	"strings"
)

// The `String` functions on lines, margins and the case of identifiers, on
// code units as JS runs them.

// lines splits at CR, LF and CRLF; a break at the end adds no line.
func lines(s string, keep bool) Value {
	units := utf16Units(s)
	out := []Value{}
	for i := 0; i < len(units); {
		start := i
		for i < len(units) && units[i] != '\r' && units[i] != '\n' {
			i++
		}
		end := i
		if i < len(units) {
			if units[i] == '\r' && i+1 < len(units) && units[i+1] == '\n' {
				i++
			}
			i++
			if keep {
				end = i
			}
		}
		out = append(out, fromUnits(units[start:end]))
	}
	return out
}

func Lines(s string) Value               { return lines(s, false) }
func LinesWithSeparators(s string) Value { return lines(s, true) }

// StripMarginWith drops, from each line, what comes before `margin` when
// only spaces and control characters do.
func StripMarginWith(margin, s string) string {
	m := utf16Units(margin)
	var out []uint16
	for _, line := range List(LinesWithSeparators(s)) {
		units := utf16Units(line.(string))
		i := 0
		for i < len(units) && units[i] <= ' ' {
			i++
		}
		if i < len(units) && len(m) > 0 && units[i] == m[0] {
			units = units[i+1:]
		}
		out = append(out, units...)
	}
	return fromUnits(out)
}

func StripMargin(s string) string { return StripMarginWith("|", s) }

func unit(units []uint16, i int) string {
	if i >= len(units) {
		return ""
	}
	return fromUnits(units[i : i+1])
}

func snakeTo(s string, pascal bool) string {
	units := utf16Units(s)
	if len(units) == 0 || len(units)%2 == 0 && strings.Trim(s, "_") == "" {
		return ""
	}
	out := unit(units, 0)
	if pascal {
		out = ToUpperCase(out)
	}
	for i := 1; i < len(units); i++ {
		if units[i] == '_' {
			i++
			out += ToUpperCase(unit(units, i))
		} else {
			out += unit(units, i)
		}
	}
	return out
}

func SnakeToCamel(s string) string  { return snakeTo(s, false) }
func SnakeToPascal(s string) string { return snakeTo(s, true) }
func SnakeToKebab(s string) string  { return strings.ReplaceAll(s, "_", "-") }
func KebabToSnake(s string) string  { return strings.ReplaceAll(s, "-", "_") }

var upperLetter = lazyRegexp{pattern: `([A-Z])`}

func CamelToSnake(s string) string {
	return ToLowerCase(upperLetter.re().ReplaceAllString(s, "_${1}"))
}

func PascalToSnake(s string) string {
	units := utf16Units(s)
	if len(units) == 0 {
		return ""
	}
	return ToLowerCase(unit(units, 0) + upperLetter.re().ReplaceAllString(fromUnits(units[1:]), "_${1}"))
}

var (
	splitCase = []lazyRegexp{
		{pattern: `([a-z0-9])([A-Z])`},
		{pattern: `([A-Z])([A-Z][a-z])`},
		{pattern: `(?i)([A-Z])([0-9])`},
		{pattern: `(?i)([0-9])([A-Z])`},
	}
	stripCase = lazyRegexp{pattern: `(?i)[^A-Z0-9]+`}
)

// words is the words of an identifier, each transformed, joined by
// `delimiter`.
func words(s string, splits []lazyRegexp, delimiter string, transform func(w string, i int) string) string {
	for i := range splits {
		s = splits[i].re().ReplaceAllString(s, "${1}\x00${2}")
	}
	s = strings.Trim(stripCase.re().ReplaceAllString(s, "\x00"), "\x00")
	if s == "" {
		return ""
	}
	parts := strings.Split(s, "\x00")
	for i, p := range parts {
		parts[i] = transform(p, i)
	}
	return strings.Join(parts, delimiter)
}

func lower(w string, _ int) string { return ToLowerCase(w) }
func upper(w string, _ int) string { return ToUpperCase(w) }

func pascalWord(w string, _ int) string {
	units := utf16Units(w)
	return ToUpperCase(unit(units, 0)) + ToLowerCase(fromUnits(units[min(1, len(units)):]))
}

func NoCase(s string) string       { return words(s, splitCase, " ", lower) }
func KebabCase(s string) string    { return words(s, splitCase, "-", lower) }
func SnakeCase(s string) string    { return words(s, splitCase, "_", lower) }
func ConstantCase(s string) string { return words(s, splitCase, "_", upper) }
func PascalCase(s string) string   { return words(s, splitCase, "", pascalWord) }
func ConfigCase(s string) string   { return words(s, splitCase[:2], "_", upper) }

func CamelCase(s string) string {
	return words(s, splitCase, "", func(w string, i int) string {
		if i == 0 {
			return lower(w, i)
		}
		return pascalWord(w, i)
	})
}
